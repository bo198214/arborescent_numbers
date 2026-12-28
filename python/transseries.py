#!/usr/bin/env python3
"""Compare the functions of fractional trees for large x with transseries, also for trees with inverses.

    python3 transseries.py '[1]~[1,1]' '[1,1]'               which function is greater for large x?
    python3 transseries.py '[1]~[1,1]'                       the expansion of one function
    options:  --terms N    terms in each of the two smallest scale elements (default 8)
              --powers P   terms in each greater scale element (default 5)
              --digits D   digits of the coefficients (default 40)
              --seconds S  time limit (default 5)
              --check Y    also compare the values at ln x = Y, with high precision

The input syntax is that of arborder.py.  Everything is written in the coordinate y = ln x: the tree t is
the function t^(y) = ln t(e^y).  Then [b1,...,bk] is y*exp(b1^+...+bk^), and products are compositions.

Method
  1. Equality is decided exactly by the reduced form (arborder.py).
  2. The exponentiality lambda(1) = 0, lambda(rs) = lambda(r)+lambda(s), lambda(r~) = -lambda(r),
     lambda(r+s) = max(lambda(r)+1, lambda(s)) decides if it is different for the two trees.
  3. Otherwise f < g if and only if D = sum(A^) - sum(B^) < 0 for large y, where f g~ is reduced to
     sums of smaller trees as in arborder.py.  D is expanded, and its leading coefficient decides.

Expansions
  A series is a sum of c*t^e with descending real e.  Here t is the greatest element of a scale such as
  ln y < y < exp(y) < exp(y*exp(y)), and each coefficient c is again a series, in smaller elements of the
  scale.  Each of these series is cut off separately after N or P terms.  So the terms with exp(-y) are reached
  although infinitely many powers of 1/y come before them.
  The function v = t^ of a tree t = [A]~[B] solves ln v + sum A^(v) = ln y + sum B^(y).  This is done by
  Newton's method with series.

What is not proved
  * A number is taken for 0 if it is smaller than 10^-D in comparison to the summands it comes from.  In
    Newton's method corrections below 10^(-3D/2) are ignored.
  * A series is taken for 0 if all its computed terms vanish.  The result lists these cases in `assumed`.
  If all known terms of D vanish, the answer is "undecided", never "equal".
"""
from __future__ import annotations

import argparse
import decimal
import sys
import time
from collections import Counter
from dataclasses import dataclass, field
from decimal import Decimal
from functools import lru_cache


from arborder import ONE, Tree, difference, parse

ZERO, UNIT = Decimal(0), Decimal(1)


class Undecided(ArithmeticError):
    """The computation needs more terms or more digits."""


# ---------------------------------------------------------------------------------------------------
# 1. Series
# ---------------------------------------------------------------------------------------------------

class Element:
    """An element t of the scale.  `log` is the series ln t, or None if it was not needed yet."""
    __slots__ = ("rank", "log", "name")

    def __init__(self, log, name):
        self.rank, self.log, self.name = 0, log, name


class Series:
    """sum of c*t^e over (e, c) in terms, with descending e.  If `order` is not None, then all terms with
    exponents <= order are unknown.  The coefficients are numbers or series in smaller elements.
    A series without terms is a series of which we only know that it is O(t^order)."""
    __slots__ = ("elem", "terms", "order")

    def __init__(self, elem, terms, order):
        self.elem, self.terms, self.order = elem, terms, order

    def top(self):
        return self.terms[0][0] if self.terms else self.order


def visible(a) -> bool:
    """Is a known to be different from 0?"""
    if isinstance(a, Series):
        return any(visible(c) for _, c in a.terms)
    return a != 0


def _max(*orders):
    return max((o for o in orders if o is not None), default=None)


class Expansion:
    """The arithmetic of series for a fixed number of terms and digits, with a growing scale."""

    def __init__(self, terms=8, powers=5, digits=40, seconds=None):
        if terms < 2 or powers < 2 or digits < 5:
            raise ValueError("at least 2 terms, 2 powers and 5 digits are necessary")
        self.n = terms
        self.powers = powers
        self.deadline = None if seconds is None else time.monotonic() + seconds
        self.digits = digits
        self.ctx = decimal.Context(prec=2 * digits + 10, Emax=decimal.MAX_EMAX, Emin=decimal.MIN_EMIN,
                                   traps=[decimal.InvalidOperation, decimal.DivisionByZero,
                                          decimal.Overflow])
        self.eps = Decimal(10) ** -digits
        self.quantum = Decimal(10) ** -(3 * digits // 2)
        self.exponents: dict = {}
        self.assumed: list[str] = []
        self.logy = Element(None, "ln(y)")
        self.y = Element(self.power(self.logy, 1), "y")
        self.scale = [self.logy, self.y]             # ascending
        self._rank()
        self.memo: dict = {}

    def _rank(self):
        for i, t in enumerate(self.scale):
            t.rank = i

    def power(self, elem, e):
        return Series(elem, [(Decimal(e), UNIT)], None)

    def _exponent(self, e):
        """Exponents that are equal up to rounding errors are replaced by the same number."""
        key = e.quantize(self.eps)
        found = self.exponents.get(key)
        if found is None:
            for k in (key - self.eps, key + self.eps):
                if k in self.exponents:
                    return self.exponents[k]
            n = e.to_integral_value()
            found = self.exponents[key] = n if abs(e - n) <= self.eps else e
        return found

    def make(self, elem, terms, order):
        """The series with these terms (descending exponents), cut off after n visible terms."""
        out, count, n = [], 0, self.width(elem)
        for e, c in terms:
            if order is not None and e <= order:
                break
            if not isinstance(c, Series) and c == 0:
                continue
            if count == n:
                order = e
                break
            out.append((e, c))
            count += visible(c)
        if order is None:
            if not out:
                return ZERO
            if len(out) == 1 and out[0][0] == 0:
                return out[0][1]
        return Series(elem, out, order)

    def width(self, elem):
        """The number of terms of a series in this element: n for the two smallest elements, for example
        ln y and y, and `powers` for the elements that are exponentially greater."""
        return self.n if elem.rank < 2 else self.powers

    # --- ring operations

    def add(self, a, b):
        x, y = isinstance(a, Series), isinstance(b, Series)
        if not x and not y:
            s = a + b
            return ZERO if abs(s) <= self.eps * max(abs(a), abs(b)) else s
        if not x and a == 0:
            return b
        if not y and b == 0:
            return a
        if not y or (x and a.elem.rank > b.elem.rank):
            b = Series(a.elem, [(ZERO, b)], None)
        elif not x or b.elem.rank > a.elem.rank:
            a = Series(b.elem, [(ZERO, a)], None)
        out = dict(a.terms)
        for e, c in b.terms:
            out[e] = self.add(out[e], c) if e in out else c
        return self.make(a.elem, sorted(out.items(), key=lambda t: -t[0]), _max(a.order, b.order))

    def scaled(self, a, k):
        if not isinstance(a, Series):
            return a * k
        return Series(a.elem, [(e, self.scaled(c, k)) for e, c in a.terms], a.order) if k else ZERO

    def chop(self, a):
        """Remove rounding errors, which are numbers of the size 10^-prec, from a correction."""
        if not isinstance(a, Series):
            return ZERO if abs(a) < self.quantum else a
        return self.make(a.elem, [(e, self.chop(c)) for e, c in a.terms], a.order)

    def neg(self, a):
        return self.scaled(a, Decimal(-1))

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        x, y = isinstance(a, Series), isinstance(b, Series)
        if not y:
            return self.scaled(a, b)
        if not x:
            return self.scaled(b, a)
        if a.elem.rank != b.elem.rank:
            if a.elem.rank < b.elem.rank:
                a, b = b, a
            return self.make(a.elem, [(e, self.mul(c, b)) for e, c in a.terms], a.order)
        order = _max(None if a.order is None else self._exponent(a.order + b.top()),
                     None if b.order is None else self._exponent(b.order + a.top()))
        pairs: dict = {}
        for e, c in a.terms:
            for f, d in b.terms:
                g = self._exponent(e + f)
                if order is None or g > order:
                    pairs.setdefault(g, []).append((c, d))
        out, count, n = [], 0, self.width(a.elem)
        for g in sorted(pairs, reverse=True):
            if count == n:
                order = g
                break
            s = ZERO
            for c, d in pairs[g]:
                s = self.add(s, self.mul(c, d))
            out.append((g, s))
            count += visible(s)
        return self.make(a.elem, out, order)

    # --- leading terms

    def _assume(self, elem, e, what):
        power = f"{elem.name}^0" if e == 0 else self._power_str(elem, e)
        s = f"the coefficient of {power} in {what}"
        if s not in self.assumed:
            self.assumed.append(s)

    def _cut(self, a, what):
        """Remove the leading coefficients of which no non-zero term is known."""
        terms = a.terms
        if not visible(a):
            raise Undecided(f"no non-zero term of {what} is known")
        while not visible(terms[0][1]):
            self._assume(a.elem, terms[0][0], what)
            terms = terms[1:]
        return Series(a.elem, terms, a.order)

    def lead(self, a, what="a series"):
        """The leading term as ({element: exponent}, coefficient)."""
        mono = {}
        while isinstance(a, Series):
            a = self._cut(a, what)
            e, c = a.terms[0]
            if e:
                mono[a.elem] = e
            a = c
        return mono, a

    @staticmethod
    def growth(mono):
        """A key that orders monomials by their growth."""
        return _Growth(sorted(((t.rank, e) for t, e in mono.items()), reverse=True))

    # --- 1/a, ln, exp

    def _small(self, a, what):
        """a = c * t^e * (1 + d) with d consisting of negative powers of t; returns t, e, c, 1/c, d."""
        a = self._cut(a, what)
        e, c = a.terms[0]
        ci = self.inv(c)
        order = None if a.order is None else self._exponent(a.order - e)
        d = self.make(a.elem, [(self._exponent(f - e), self.mul(x, ci)) for f, x in a.terms[1:]], order)
        return a.elem, e, c, ci, d

    def _horner(self, d, step):
        """r = O(1), then r = step(k, d*r) for k = width, ..., 1.  Every step gains a factor d."""
        if self.deadline is not None and time.monotonic() > self.deadline:
            raise Undecided("time limit")
        if not isinstance(d, Series):
            return step(1, ZERO)
        r = Series(d.elem, [], ZERO)
        for k in range(self.width(d.elem), 0, -1):
            r = step(k, self.mul(d, r))
        return r

    def inv(self, a):
        if not isinstance(a, Series):
            return UNIT / a
        t, e, _, ci, d = self._small(a, "a denominator")
        r = self._horner(d, lambda k, x: self.sub(UNIT, x))
        return self.mul(self.mul(r, ci), self.power(t, -e))

    def ln(self, a):
        if not isinstance(a, Series):
            if a <= 0:
                raise Undecided("logarithm of a number that is not positive")
            return a.ln()
        t, e, c, _, d = self._small(a, "a logarithm")
        r = self.mul(d, self._horner(d, lambda k, x: self.sub(UNIT / k, x)))
        r = self.add(r, self.ln(c))
        return self.add(r, self.scaled(self.log_of(t), e)) if e else r

    def log_of(self, t):
        if t.log is None:                             # t is the smallest element
            new = Element(None, f"ln({t.name})")
            t.log = self.power(new, 1)
            self.scale.insert(0, new)
            self._rank()
        return t.log

    def exp(self, a):
        if not isinstance(a, Series):
            return a.exp()
        if a.order is not None and a.order >= 0:
            if not visible(a):
                self._assume(a.elem, a.top(), "an exponent")
                return UNIT
            raise Undecided("an exponent is not known up to o(1)")
        large = [(e, c) for e, c in a.terms if e > 0]
        const = next((c for e, c in a.terms if e == 0), ZERO)
        small = Series(a.elem, [(e, c) for e, c in a.terms if e < 0], a.order)
        r = UNIT
        if small.terms or small.order is not None:
            r = self._horner(small, lambda k, x: self.add(UNIT, self.scaled(x, UNIT / k)))
        while large and not visible(large[0][1]):
            self._assume(a.elem, large[0][0], "an exponent")
            large = large[1:]
        if not large:
            return self.mul(r, self.exp(const))
        # exp of the large part is a power of an element of the scale, up to a smaller factor
        large = Series(a.elem, large, None)
        mono, c = self.lead(large)
        for t in self.scale:
            if t.log is not None:
                m, d = self.lead(t.log)
                if m == mono:
                    k = self._exponent(c / d)
                    rest = self.add(self.sub(large, self.scaled(t.log, k)), const)
                    return self.mul(self.mul(r, self.exp(rest)), self.power(t, k))
        t = self._new_element(large if c > 0 else self.neg(large), mono)
        return self.mul(self.mul(r, self.exp(const)), self.power(t, 1 if c > 0 else -1))

    def _new_element(self, log, mono):
        t = Element(log, f"exp({self.show(log, 1)})")
        key = self.growth(mono)
        i = len(self.scale)
        while i > 0 and (self.scale[i - 1].log is not None
                         and key < self.growth(self.lead(self.scale[i - 1].log)[0])):
            i -= 1
        self.scale.insert(i, t)
        self._rank()
        return t

    # --- trees

    def log_tree(self, t: Tree, s):
        """ln t^(w) for ln w = s, and its derivative with respect to s."""
        if t is ONE:
            return s, UNIT
        key = (t, id(s))
        if key not in self.memo:
            self.memo[key] = s, self._log_tree(t, s)      # s is stored, so its id stays unique
        return self.memo[key][1]

    def _bracket(self, xs, s):
        """ln of [xs]^ at the point with the logarithm s, and its derivative."""
        r, d = s, UNIT
        for x in xs:
            v, dv = self.log_tree(x, s)
            v = self.exp(v)
            r, d = self.add(r, v), self.add(d, self.mul(v, dv))
        return r, d

    def _log_tree(self, t, s):
        r, dr = self._bracket(t.num, s)
        if not t.den:
            return r, dr
        # Solve q + sum exp(log_tree(x, q)) = r.  If a^ is the greatest summand and the left hand side is
        # ~ c*a^, then start with the solution of c*a^ = r.  The unknown terms of q must stay unknown: with
        # a cut off q the functions x^ would get wrong large exponents.
        base = self.log_of(self.y)
        leads = [(None, ({self.logy: UNIT}, UNIT))]
        leads += [(x, self.lead(self.exp(self.log_tree(x, base)[0]))) for x in t.den]
        top = max((m for _, (m, _) in leads), key=self.growth)
        same = [(x, c) for x, (m, c) in leads if m == top]
        a, ca = same[-1]
        q = self.scaled(r, ca / sum(c for _, c in same))
        if a is not None:
            q = self.log_tree(~a, self.ln(q))[0]
        for _ in range(12 + 4 * self.n):
            v, dv = self._bracket(t.den, q)
            new = self.sub(q, self.chop(self.mul(self.sub(v, r), self.inv(dv))))
            if not visible(self.sub(new, q)):
                return new, self.mul(dr, self.inv(dv))
            q = new
        raise Undecided("Newton's method does not converge")

    def tree(self, t: Tree):
        """The expansion of t^(y)."""
        return self.exp(self.log_tree(t, self.log_of(self.y))[0])

    def combination(self, u: Counter):
        """The expansion of the sum of c*t^(y)."""
        r = ZERO
        for t, c in u.items():
            r = self.add(r, self.scaled(self.tree(t), Decimal(c)))
        return r

    # --- output

    def _power_str(self, t, e):
        e = _number(e)
        if t.name.startswith("exp("):
            return t.name if e == "1" else f"exp({e}*{t.name[4:-1]})" if self._atomic(t.name[4:-1]) \
                else f"{t.name}^{e}" if e[0] != "-" else f"{t.name}^({e})"
        return t.name if e == "1" else f"{t.name}^{e}" if e[0] != "-" else f"{t.name}^({e})"

    @staticmethod
    def _atomic(s):
        return s.isalnum()

    def term_str(self, mono, c):
        parts = [self._power_str(t, e) for t, e in sorted(mono.items(), key=lambda x: -x[0].rank)]
        k = _number(c)
        if parts and k in ("1", "-1"):
            return k[:-1] + "*".join(parts)
        return "*".join([k] + parts)

    def show(self, a, count=6):
        """The first terms of a, in descending order."""
        out = []

        def walk(a, mono):
            """Returns False if the following terms are smaller than unknown ones."""
            if not isinstance(a, Series):
                out.append(self.term_str(mono, a))
                return True
            for e, c in a.terms:
                if len(out) >= count:
                    return False
                if not walk(c, {**mono, a.elem: e} if e else mono):
                    return False
            return a.order is None
        if not isinstance(a, Series) and a == 0:
            return "0"
        complete = walk(a, {})
        return " + ".join(out).replace("+ -", "- ") + ("" if complete else " + ...")


@dataclass(frozen=True)
class _Growth:
    items: list

    def __lt__(self, other):
        a, b = dict(self.items), dict(other.items)
        for rank in sorted(set(a) | set(b), reverse=True):
            x, y = a.get(rank, 0), b.get(rank, 0)
            if x != y:
                return x < y
        return False


def _number(x: Decimal) -> str:
    with decimal.localcontext() as c:
        c.prec = 12
        x = (+x).normalize()
        return f"{x:f}" if -6 < x.adjusted() < 13 else str(x)


# ---------------------------------------------------------------------------------------------------
# 2. Comparison at infinity
# ---------------------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def exponentiality(t: Tree) -> int:
    """The homomorphism lambda.  If lambda(f) < lambda(g), then f < g for large x."""
    def bracket(xs):
        return max([0] + [exponentiality(x) + 1 for x in xs])
    return bracket(t.num) - bracket(t.den)


@dataclass
class Result:
    sign: int | None                # -1, 0, 1 for f <, =, > g for large x;  None if it is undecided
    method: str                     # "equality", "exponentiality" or "transseries"
    lead: str = ""                  # the leading term of D (see above), which has the sign `sign`
    terms: int = 0                  # the numbers of terms and powers that were used
    powers: int = 0
    assumed: list = field(default_factory=list)     # series taken for 0 because their known terms vanish
    reason: str = ""                # why it is undecided


# The numbers of terms and powers that are tried one after the other, before the numbers given by the user
STAGES = ((3, 3), (4, 3), (4, 4), (4, 5), (8, 4))


def compare(f: Tree, g: Tree, terms=8, powers=5, digits=40, seconds=5, shortcut=True) -> Result:
    """Compare f and g for large x.  With shortcut=False the exponentiality is not used."""
    if f is g:
        return Result(0, "equality")
    if shortcut:
        d = exponentiality(f) - exponentiality(g)
        if d:
            return Result(1 if d > 0 else -1, "exponentiality")
    end = None if seconds is None else time.monotonic() + seconds
    u = difference(g, f)
    result, reason = None, ""
    # Begin with few terms.  A result without assumptions is accepted at once, otherwise the last one counts.
    for n, p in dict.fromkeys((min(n, terms), min(p, powers)) for n, p in STAGES + ((terms, powers),)):
        x = Expansion(n, p, digits, None if end is None else end - time.monotonic())
        try:
            with decimal.localcontext(x.ctx):
                mono, c = x.lead(x.combination(u), "D")
                result = Result(1 if c > 0 else -1, "transseries", x.term_str(mono, c), n, p, x.assumed)
        except Undecided as e:
            reason = str(e)
        except decimal.DecimalException as e:
            reason = f"numbers too large or too small ({type(e).__name__})"
        if result and not result.assumed:
            break
    return result or Result(None, "transseries", terms=terms, powers=powers, reason=reason)


def expand(t: Tree, terms=8, powers=5, digits=40, seconds=5, count=6) -> str:
    """The first terms of the expansion of t^(y) = ln t(e^y)."""
    x = Expansion(terms, powers, digits, seconds)
    with decimal.localcontext(x.ctx):
        return x.show(x.tree(t), count)


# ---------------------------------------------------------------------------------------------------
# 3. Values, as an independent check
# ---------------------------------------------------------------------------------------------------

def _log_value(t: Tree, s: Decimal, memo: dict, end: float):
    """ln t^(w) for ln w = s, and its derivative with respect to s, in the current decimal context."""
    if t is ONE:
        return s, UNIT
    if (t, s) in memo:
        return memo[t, s]
    if time.monotonic() > end:
        raise Undecided("time limit")

    def bracket(xs, s):
        r, d = s, UNIT
        for x in xs:
            v, dv = _log_value(x, s, memo, end)
            v = v.exp()
            r, d = r + v, d + v * dv
        return r, d

    def try_bracket(q):
        try:
            return bracket(t.den, q)
        except decimal.Overflow:
            return None

    r, dr = bracket(t.num, s)
    if t.den:
        if r <= 0:
            raise Undecided("y is too small")
        # Solve bracket(q) = r.  Enclose the solution, then Newton steps for the logarithms, or bisection.
        # The numbers can be huge, therefore the upper bound is squared and the bisection is geometric.
        def too_great(q):
            v = try_bracket(q)
            return v is None or v[0] > r

        def middle(lo, hi):
            return (lo * hi).sqrt() if lo > 1 else (lo + hi) / 2

        lo, hi = ZERO, r                              # bracket(q) > q, so q < r
        if too_great(lo):
            lo, hi, w = -UNIT, ZERO, UNIT
            while too_great(lo):
                w *= 2
                lo, hi = lo - w, lo
        else:
            w = Decimal(2)
            while w < r and not too_great(w):
                lo, w = w, w * w
            hi = min(w, r)
        target = r.ln()
        q, tol = middle(lo, hi), Decimal(10) ** (8 - decimal.getcontext().prec)
        for _ in range(4 * decimal.getcontext().prec):
            v = try_bracket(q)
            if v is None or v[0] > r:
                hi = q
            else:
                lo = q
            new = middle(lo, hi)
            if v is not None and v[0] > 0:
                step = (v[0].ln() - target) * v[0] / v[1]
                if abs(step) <= tol * max(abs(q), UNIT):
                    q -= step
                    break
                if lo < q - step < hi:
                    new = q - step
            q = new
        else:
            raise Undecided("no convergence")
        r, dr = q, dr / v[1]
    memo[t, s] = r, dr
    return r, dr


def value_sign(f: Tree, g: Tree, y, max_digits=640, seconds=20) -> int | None:
    """The sign of f - g at ln x = y > 1; None if it cannot be computed within the limits."""
    if f is g:
        return 0
    u = difference(g, f)
    before, prec, end = None, 40, time.monotonic() + seconds
    while prec <= max_digits:
        ctx = decimal.Context(prec=prec, Emax=decimal.MAX_EMAX, Emin=decimal.MIN_EMIN,
                              traps=[decimal.InvalidOperation, decimal.DivisionByZero, decimal.Overflow])
        sign = None
        try:
            with decimal.localcontext(ctx):
                memo: dict = {}
                xs = [c * _log_value(t, Decimal(y).ln(), memo, end)[0].exp() for t, c in u.items()]
                d = sum(xs)
                if abs(d) > max(map(abs, xs)) * Decimal(10) ** (-prec // 2):
                    sign = 1 if d > 0 else -1
        except (decimal.DecimalException, Undecided):
            return None
        if sign and sign == before:
            return sign
        before, prec = sign, 2 * prec
    return None


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("f")
    p.add_argument("g", nargs="?")
    p.add_argument("--terms", type=int, default=8, help="terms in the two smallest scale elements (8)")
    p.add_argument("--powers", type=int, default=5, help="terms in each greater scale element (5)")
    p.add_argument("--digits", type=int, default=40, help="digits of the coefficients (40)")
    p.add_argument("--seconds", type=float, default=5, help="time limit (5)")
    p.add_argument("--check", type=Decimal, metavar="Y", help="also compare the values at ln x = Y")
    a = p.parse_args(argv)
    try:
        f = parse(a.f)
        g = parse(a.g) if a.g else None
        Expansion(a.terms, a.powers, a.digits)
        if a.check is not None and a.check <= 1:
            raise ValueError("Y must be greater than 1")
    except ValueError as e:
        p.error(str(e))
    print(f"f = {f}")
    if g is None:
        try:
            print(f"ln f(e^y) = {expand(f, a.terms, a.powers, a.digits, a.seconds)}")
        except (Undecided, decimal.DecimalException) as e:
            print(f"no expansion: {e or type(e).__name__}")
            return 1
        return 0
    print(f"g = {g}")
    r = compare(f, g, a.terms, a.powers, a.digits, a.seconds)
    sym = {-1: "<", 0: "=", 1: ">", None: "?"}
    if r.sign is None:
        print(f"infinity:  undecided with {a.terms} terms, {a.powers} powers and {a.digits} digits: {r.reason}")
    else:
        print(f"infinity:  f {sym[r.sign]} g   (by {r.method})")
    if r.lead:
        print(f"leading term of the difference D: {r.lead}")
        print(f"computed with {r.terms} terms, {r.powers} powers and {a.digits} digits")
    if r.assumed:
        print("not proved: taken for 0, because all known terms vanish:")
        for s in r.assumed:
            print(f"  {s}")
    if a.check is not None:
        print(f"values at ln x = {a.check}:  f {sym[value_sign(f, g, a.check, seconds=a.seconds)]} g")
    return 0 if r.sign is not None else 1


if __name__ == "__main__":
    sys.exit(main())
