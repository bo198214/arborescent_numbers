#!/usr/bin/env python3
"""Compute the two linear orders on the fractional trees F.

  <_1    the order by the values of the functions close to 1      (thesis, Def. 44 with a = 1)
  <_inf  the order by the values of the functions for large x     (thesis, Def. 18)

Input syntax:  1, 2 (= 1+1), [a,b,...] (= a+(b+(...+1))), a+b, a*b, a~ (inverse), parentheses.
The sum + is the operation (f+g)(x) = g(x)^f(x).  It is not associative, so a+b+c is refused.

    python3 arborder.py '[1,1]~' '[1]~'

Method
  1. Equality.  Every tree has a unique reduced form [A]~[B] with multisets A, B of reduced trees
     (thesis, 5.3.1).  `mul` is the reducing multiplication defined there.
  2. Reduction to sums.  In the coordinate y = ln x the tree [b1,...,bk] is y*exp(b1+...+bk).  If
     f~g = [A]~[B], then f < g if and only if sum(A) < sum(B).
  3. Order at 1.  Compare the power series of the two sums, with exact rational coefficients.  This
     always ends, because different trees have different series (theorem `FracTree.injective_formal`).
  4. Order at infinity.  First use only the order of the smaller trees, then search a proof with the
     rules that are proved to be sound in Lean, then expand the quotients of the summands in transseries
     with error terms.

An answer for <_inf is only given if there is such a proof, or if the first term that differs is larger
than the error term and the sign of its coefficient is certain (interval arithmetic).  Otherwise
`Undecided` is raised.

This program is not verified.  The verified programs are in ArborescentNumbers/Algorithm; they are
compiled to the executable `arborder` (see Arborder.lean).
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import mpmath
import sympy

sys.setrecursionlimit(20000)


class Undecided(Exception):
    """The program cannot decide the comparison."""


# ---------------------------------------------------------------------------------------------------
# 1. Fractional trees in reduced form
# ---------------------------------------------------------------------------------------------------

class Tree:
    """The reduced tree fraction [den]~[num].  Equal trees are the same object."""
    __slots__ = ("den", "num", "n", "id", "_str")
    pool: dict = {}

    def __new__(cls, den, num):
        key = (tuple(sorted(den, key=lambda t: t.id)), tuple(sorted(num, key=lambda t: t.id)))
        t = cls.pool.get(key)
        if t is None:
            t = object.__new__(cls)
            t.den, t.num = key
            t.n = 1 + sum(a.n for a in t.den) + sum(b.n for b in t.num)
            t.id = len(cls.pool)
            t._str = None
            cls.pool[key] = t
        return t

    def __str__(self):
        if self._str is None:
            def br(xs):
                return "[" + ",".join(sorted(map(str, xs), key=lambda s: (len(s), s))) + "]"
            if not self.den and not self.num:
                self._str = "1"
            else:
                self._str = (br(self.den) + "~" if self.den else "") + (br(self.num) if self.num else "")
        return self._str

    __repr__ = __str__

    def __mul__(self, other):
        return mul(self, other)

    def __invert__(self):
        return Tree(self.num, self.den)

    def __add__(self, other):
        return mul(bracket(mul(self, ~other)), other)      # r+s = [r s~] s

    def size(self):
        s = lambda xs: 1 + sum((x.size() for x in xs), Fraction(0))
        return Fraction(s(self.num)) / s(self.den)


ONE = Tree((), ())


def bracket(*xs):
    return Tree((), xs)


def _minus(xs, c: Counter):
    c = Counter(c)
    out = []
    for x in xs:
        if c[x] > 0:
            c[x] -= 1
        else:
            out.append(x)
    return out


@lru_cache(maxsize=None)
def mul(r: Tree, s: Tree) -> Tree:
    """The reducing multiplication (thesis, Def. 35 and Prop. 78)."""
    if r is ONE:
        return s
    if s is ONE:
        return r
    ri = ~r
    rn, sd = r.num, s.den
    if rn and sd and not set(rn).isdisjoint(sd):
        h = Counter(rn) & Counter(sd)
        rn, sd = _minus(rn, h), _minus(sd, h)
    num1 = [mul(x, s) for x in rn]
    den1 = [mul(x, ri) for x in sd]
    if r.den and s.num:
        # Removable pairs (x, y) satisfy x in r.den, y in s.num, and x~ y is the value v of the
        # product.  For a given v every x belongs to at most one y.  The factors get smaller, so the
        # recursion ends.
        cd, cn = Counter(r.den), Counter(s.num)
        n = 1 + sum(x.n for x in num1) + sum(x.n for x in den1) + r.n + s.n - 2 \
            - sum(x.n for x in r.num) - sum(x.n for x in s.den)
        pairs: dict = {}
        for x in cd:
            for y in cn:
                v = mul(~x, y)
                k, ps = pairs.get(v, (0, ()))
                pairs[v] = k + min(cd[x], cn[y]) * (x.n + y.n), ps + ((x, y),)
        for v, (k, ps) in pairs.items():
            if n - k == v.n:
                dx = Counter({x: min(cd[x], cn[y]) for x, y in ps})
                dy = Counter({y: min(cd[x], cn[y]) for x, y in ps})
                if Tree(den1 + _minus(r.den, dx), num1 + _minus(s.num, dy)) is v:
                    return v
    return Tree(den1 + list(r.den), num1 + list(s.num))


def parse(text: str) -> Tree:
    s = "".join(text.split()).replace("⊕", "+").replace("·", "*").replace("∼", "~")
    pos = 0

    def peek():
        return s[pos] if pos < len(s) else ""

    def eat(c):
        nonlocal pos
        if peek() != c:
            raise ValueError(f"expected {c!r} at position {pos} of {s!r}")
        pos += 1

    def expr():
        a = prod()
        if peek() == "+":
            eat("+")
            b = prod()
            if peek() == "+":
                raise ValueError("+ is not associative, please write parentheses")
            return a + b
        return a

    def prod():
        a = atom()
        while peek() and peek() in "*[(12":
            if peek() == "*":
                eat("*")
            a = a * atom()
        return a

    def atom():
        nonlocal pos
        c = peek()
        if c == "1":
            pos += 1
            a = ONE
        elif c == "2":
            pos += 1
            a = bracket(ONE)
        elif c == "(":
            eat("(")
            a = expr()
            eat(")")
        elif c == "[":
            eat("[")
            xs = []
            if peek() != "]":
                xs.append(expr())
                while peek() == ",":
                    eat(",")
                    xs.append(expr())
            eat("]")
            a = bracket(*xs)
        else:
            raise ValueError(f"unexpected {c!r} at position {pos} of {s!r}")
        while peek() == "~":
            eat("~")
            a = ~a
        return a

    t = expr()
    if pos != len(s):
        raise ValueError(f"unexpected {peek()!r} at position {pos} of {s!r}")
    return t


def difference(f: Tree, g: Tree) -> Counter:
    """Integer combination u of trees with sign(g - f) = sign(u) at every point."""
    h = mul(~f, g)
    u = Counter(h.num)
    u.subtract(Counter(h.den))
    return Counter({t: c for t, c in u.items() if c})


# ---------------------------------------------------------------------------------------------------
# 2. The order at 1: power series over Q
# ---------------------------------------------------------------------------------------------------

def _smul(a, b, n):
    c = [Fraction(0)] * n
    for i, x in enumerate(a):
        if x:
            for j in range(n - i):
                if b[j]:
                    c[i + j] += x * b[j]
    return c


def _sexp(v, n):                                 # v(0) = 0;  e' = v' e
    e = [Fraction(1)] + [Fraction(0)] * (n - 1)
    for k in range(1, n):
        e[k] = sum((j * v[j] * e[k - j] for j in range(1, k + 1)), Fraction(0)) / k
    return e


def _scomp(a, b, n):                             # a(b(X))
    r = [Fraction(0)] * n
    for x in reversed(a):
        r = _smul(r, b, n)
        r[0] += x
    return r


def _sinv(a, n):                                 # a = X + ...;  solve a(q) = X
    q = [Fraction(0)] * n
    if n > 1:
        q[1] = Fraction(1)
    for k in range(2, n):
        q[k] = -_scomp(a[:k + 1], q[:k + 1], k + 1)[k]
    return q


@lru_cache(maxsize=None)
def series(t: Tree, n: int):
    """The coefficients of the series of t in the coordinate ln x, up to X^(n-1)."""
    def br(xs):
        v = [Fraction(0)] * n
        for x in xs:
            v = [a + b for a, b in zip(v, series(x, n))]
        return ([Fraction(0)] + _sexp(v, n))[:n]
    r = br(t.num)
    return tuple(_scomp(_sinv(br(t.den), n), r, n) if t.den else r)


def compare_at_one(f: Tree, g: Tree) -> int:
    """-1, 0, 1 for f <_1 g, f = g, f >_1 g."""
    if f is g:
        return 0
    u = difference(f, g)
    n = 4
    while True:
        for k in range(n):
            c = sum((m * series(t, n)[k] for t, m in u.items()), Fraction(0))
            if c:
                return -1 if c > 0 else 1
        n *= 2


# ---------------------------------------------------------------------------------------------------
# 3. Constants: rational numbers, exp, log
# ---------------------------------------------------------------------------------------------------

class Const:
    """Exact constants.  A Fraction if rational, otherwise a sympy expression."""

    @staticmethod
    def norm(e):
        if isinstance(e, (int, Fraction)):
            return Fraction(e)
        e = sympy.expand(e)
        return Fraction(int(e.p), int(e.q)) if e.is_Rational else e

    @staticmethod
    def sym(c):
        return sympy.Rational(c.numerator, c.denominator) if isinstance(c, Fraction) else c


def c_add(a, b):
    if isinstance(a, Fraction) and isinstance(b, Fraction):
        return a + b
    return Const.norm(Const.sym(a) + Const.sym(b))


@lru_cache(maxsize=None)
def c_mul(a, b):
    if isinstance(a, Fraction) and isinstance(b, Fraction):
        return a * b
    return Const.norm(Const.sym(a) * Const.sym(b))


@lru_cache(maxsize=None)
def c_inv(a):
    if isinstance(a, Fraction):
        return 1 / a
    return Const.norm(sympy.radsimp(1 / a) if a.is_algebraic else 1 / a)


@lru_cache(maxsize=None)
def c_log(a):
    if a == 1:
        return Fraction(0)
    if isinstance(a, Fraction):
        e = sum(k * sympy.log(p) for p, k in sympy.factorint(a.numerator).items())
        e -= sum(k * sympy.log(p) for p, k in sympy.factorint(a.denominator).items())
        return Const.norm(e)
    f = sympy.factor_terms(a)
    return Const.norm(sympy.expand_log(sympy.log(f), force=True))


@lru_cache(maxsize=None)
def c_exp(a):
    if a == 0:
        return Fraction(1)
    return Const.norm(sympy.powsimp(sympy.exp(Const.sym(a))))


def _interval(e, iv):
    if e.is_Rational:
        return iv.mpf(int(e.p)) / iv.mpf(int(e.q))
    if e is sympy.E:
        return iv.exp(iv.mpf(1))
    if e.is_Add:
        r = iv.mpf(0)
        for x in e.args:
            r += _interval(x, iv)
        return r
    if e.is_Mul:
        r = iv.mpf(1)
        for x in e.args:
            r *= _interval(x, iv)
        return r
    if isinstance(e, sympy.exp):
        return iv.exp(_interval(e.args[0], iv))
    if isinstance(e, sympy.log):
        return iv.log(_interval(e.args[0], iv))
    if e.is_Pow:
        b, x = e.args
        if x.is_Integer:
            return _interval(b, iv) ** int(x)
        return iv.exp(_interval(x, iv) * iv.log(_interval(b, iv)))
    raise Undecided(f"constant {e}")


@lru_cache(maxsize=None)
def c_sign(a) -> int:
    """The sign of a constant.  Not zero only by interval arithmetic, zero only by a symbolic proof."""
    if isinstance(a, Fraction):
        return (a > 0) - (a < 0)
    iv = mpmath.iv
    old = iv.prec
    try:
        for prec in (80, 400):
            iv.prec = prec
            r = _interval(a, iv)
            if r.a > 0:
                return 1
            if r.b < 0:
                return -1
        if sympy.simplify(sympy.expand_log(a, force=True)) == 0:
            return 0
    finally:
        iv.prec = old
    raise Undecided(f"cannot decide whether the constant {a} is zero")


# ---------------------------------------------------------------------------------------------------
# 4. Transseries for z -> infinity with an error term
# ---------------------------------------------------------------------------------------------------

class Mono:
    """A monomial: L_k = ln...ln z (k times), or exp of a finite sum of large monomials (`log`)."""
    __slots__ = ("k", "_log", "id")
    pool: dict = {}

    @classmethod
    def atom(cls, k):
        m = cls.pool.get(k)
        if m is None:
            m = object.__new__(cls)
            m.k, m._log, m.id = k, None, len(cls.pool)
            cls.pool[k] = m
        return m

    @classmethod
    def exp(cls, log):
        log = tuple(log)
        if len(log) == 1 and log[0][1] == 1 and log[0][0].k is not None and log[0][0].k >= 1:
            return cls.atom(log[0][0].k - 1)
        key = tuple((m.id, c) for m, c in log)
        m = cls.pool.get(key)
        if m is None:
            m = object.__new__(cls)
            m.k, m._log, m.id = None, log, len(cls.pool)
            cls.pool[key] = m
        return m

    @property
    def log(self):
        return self._log if self.k is None else ((Mono.atom(self.k + 1), Fraction(1)),)

    def __str__(self):
        if self.k is not None:
            return "z" if self.k == 0 else "ln" * 0 + "ln(" * self.k + "z" + ")" * self.k
        if not self._log:
            return "1"
        pw, ex = [], []
        for m, c in self._log:
            if m.k is not None and m.k >= 1:
                pw.append(str(Mono.atom(m.k - 1)) + ("" if c == 1 else f"^({c})"))
            else:
                ex.append((m, c))
        if ex:
            pw.append("exp(" + " + ".join(f"({c})*{m}" for m, c in ex) + ")")
        return "*".join(pw)

    __repr__ = __str__


UNIT = Mono.exp(())


def _merge(a, b, sb=1):
    """a + sb*b for two descending lists of (monomial, coefficient)."""
    out, i, j = [], 0, 0
    while i < len(a) or j < len(b):
        if j == len(b):
            o = 1
        elif i == len(a):
            o = -1
        else:
            o = m_cmp(a[i][0], b[j][0])
        if o > 0:
            out.append(a[i]); i += 1
        elif o < 0:
            out.append((b[j][0], b[j][1] if sb == 1 else c_mul(Fraction(sb), b[j][1]))); j += 1
        else:
            c = c_add(a[i][1], b[j][1] if sb == 1 else c_mul(Fraction(sb), b[j][1]))
            if c_sign(c):
                out.append((a[i][0], c))
            i += 1; j += 1
    return out


@lru_cache(maxsize=None)
def m_cmp(a: Mono, b: Mono) -> int:
    """1, 0, -1 for a >> b, a = b, a << b."""
    if a is b:
        return 0
    if a.k is not None and b.k is not None:
        return 1 if a.k < b.k else -1
    d = _merge(a.log, b.log, -1)
    return c_sign(d[0][1]) if d else 0


@lru_cache(maxsize=None)
def m_mul(a: Mono, b: Mono, s: int = 1) -> Mono:
    return Mono.exp(_merge(a.log, b.log, s))


# error terms: (monomial, 1) is O(monomial), (monomial, 0) is o(monomial), None is 0
def e_max(a, b):
    if a is None:
        return b
    if b is None:
        return a
    o = m_cmp(a[0], b[0])
    return a if o > 0 or (o == 0 and a[1] >= b[1]) else b


def e_mul(a, b):
    return None if a is None or b is None else (m_mul(a[0], b[0]), min(a[1], b[1]))


def e_small(e):
    """The error term tends to 0."""
    if e is None:
        return True
    o = m_cmp(e[0], UNIT)
    return o < 0 or (o == 0 and e[1] == 0)


class TS:
    """A finite sum of terms (monomial, coefficient), descending, plus an error term."""
    __slots__ = ("t", "err")
    N = 6

    def __init__(self, t, err=None):
        t = list(t)
        if len(t) > TS.N:
            err = e_max(err, (t[TS.N][0], 1))
            t = t[:TS.N]
        if err is not None:
            while t:
                o = m_cmp(t[-1][0], err[0])
                if o < 0 or (o == 0 and err[1] == 1):
                    t.pop()
                else:
                    break
        self.t, self.err = t, err

    def bound(self):
        return (self.t[0][0], 1) if self.t else self.err

    def __add__(self, o):
        return TS(_merge(self.t, o.t), e_max(self.err, o.err))

    def __sub__(self, o):
        return TS(_merge(self.t, o.t, -1), e_max(self.err, o.err))

    def scale(self, c):
        return TS([(m, c_mul(x, c)) for m, x in self.t], self.err)

    def shift(self, m, s=1):
        return TS([(m_mul(x, m, s), c) for x, c in self.t],
                  None if self.err is None else (m_mul(self.err[0], m, s), self.err[1]))

    def __mul__(self, o):
        err = e_max(e_max(e_mul(self.err, o.bound()), e_mul(self.bound(), o.err)), e_mul(self.err, o.err))
        r = TS([], err)
        for m, c in o.t:
            r = r + self.shift(m).scale(c)
        return r

    def lead(self):
        if not self.t:
            raise Undecided("the terms cancel up to the error term")
        return self.t[0]

    def split(self):
        """ln-form: leading monomial, leading coefficient, eps with self = c*m*(1+eps)."""
        m, c = self.lead()
        rest = TS(self.t[1:], self.err).shift(m, -1).scale(c_inv(c))
        return m, c, rest

    def limit(self):
        """+-inf as strings, or the finite limit."""
        if self.t:
            m, c = self.t[0]
            o = m_cmp(m, UNIT)
            if o > 0:
                return "+inf" if c_sign(c) > 0 else "-inf"
            if o == 0:
                return c
            return Fraction(0)
        if e_small(self.err):
            return Fraction(0)
        raise Undecided("no limit up to the error term")

    def __str__(self):
        s = " + ".join(f"({c})*{m}" for m, c in self.t) or "0"
        if self.err:
            s += f" + {'O' if self.err[1] else 'o'}({self.err[0]})"
        return s

    __repr__ = __str__


def const(c, err=None):
    return TS([(UNIT, c)] if c != 0 else [], err)


def power_series(eps: TS, coeff):
    """sum of coeff(k) eps^k for a small eps, coeff(1) != 0."""
    if eps.t and m_cmp(eps.t[0][0], UNIT) >= 0:
        raise Undecided("argument of a power series is not small")
    if not e_small(eps.err):
        raise Undecided("error term is not small")
    r = const(coeff(0), eps.err)
    p = const(Fraction(1))
    k = 1
    while eps.t:
        p = p * eps
        r = r + p.scale(coeff(k))
        if not p.t:
            break
        if k > TS.N:
            r = r + TS([], (p.t[0][0], 1))
            break
        if r.err is not None:
            o = m_cmp(p.t[0][0], r.err[0])
            if o < 0 or (o == 0 and r.err[1] == 1):
                break
        k += 1
    return r


def _fact(k):
    r = Fraction(1)
    for i in range(2, k + 1):
        r /= i
    return r


def ts_exp(f: TS) -> TS:
    if not e_small(f.err):
        raise Undecided("exponent has infinitely many large terms")
    large, c, small = [], Fraction(0), []
    for m, x in f.t:
        o = m_cmp(m, UNIT)
        if o > 0:
            large.append((m, x))
        elif o == 0:
            c = x
        else:
            small.append((m, x))
    return power_series(TS(small, f.err), _fact).shift(Mono.exp(large)).scale(c_exp(c))


def ts_log(f: TS) -> TS:
    m, c, eps = f.split()
    if c_sign(c) < 0:
        raise Undecided("logarithm of a negative function")
    r = power_series(eps, lambda k: Fraction((-1) ** (k + 1), k) if k else Fraction(0))
    return TS(m.log) + const(c_log(c)) + r


def ts_exp_quotient(d: TS) -> TS:
    """exp(d) for the logarithm d of a bounded quotient; o(1) if only d -> -infinity is known."""
    try:
        return ts_exp(d)
    except Undecided:
        if d.limit() == "-inf":
            return TS([], (UNIT, 0))
        raise


LNZ = TS([(Mono.atom(1), Fraction(1))])


def eval_log(t: Tree, lam: TS) -> TS:
    """ln t(p), where lam = ln p and p -> infinity."""
    r = lam
    for b in t.num:
        r = r + ts_exp(eval_log(b, lam))
    return solve(t.den, r) if t.den else r


def quotients(logs, coeffs):
    """The index of a largest function, and sum(c_i * f_i / f_max), for given ln f_i."""
    best = 0
    for i in range(1, len(logs)):
        lim = (logs[i] - logs[best]).limit()
        if lim == "+inf" or (lim != "-inf" and c_sign(lim) > 0):
            best = i
    s = TS([])
    for i, l in enumerate(logs):
        s = s + (const(Fraction(1)) if i == best else ts_exp_quotient(l - logs[best])).scale(Fraction(coeffs[i]))
    return best, s


_dominant: dict = {}


def solve(den, r: TS) -> TS:
    """The solution Q = ln q of  Q + sum(a(q) for a in den) = r.

    Let f be a largest one of the functions ln q and a(q), and let rho(q) = f(q)/(ln q + sum a(q)).  The
    quotient rho tends to a constant 1/kappa, and f(q) = r*rho(q).  We start with rho = 1/kappa + o(1) and
    insert the result again.  Every step maps a correct expansion with error term to a correct one."""
    def functions(q):
        return [ts_log(q)] + [eval_log(a, q) for a in den]
    key = (den, TS.N)
    if key not in _dominant:
        best, s = quotients(functions(LNZ), [1] * (len(den) + 1))
        _dominant[key] = (best, s.limit())
    best, kappa = _dominant[key]
    lnr = ts_log(r)
    lnrho = const(c_mul(Fraction(-1), c_log(kappa)), (UNIT, 0))
    old = None
    for _ in range(8 * TS.N):
        f = lnr + lnrho
        q = ts_exp(f) if best == 0 else eval_log(~den[best - 1], f)
        if old is not None:
            if q.err is None or old.err is None:
                return q
            o = m_cmp(q.err[0], old.err[0])
            if o > 0 or (o == 0 and q.err[1] >= old.err[1]):
                return q
        old = q
        logs = functions(q)
        s = TS([])
        for i, l in enumerate(logs):
            s = s + (const(Fraction(1)) if i == best else ts_exp_quotient(l - logs[best]))
        lnrho = TS([]) - ts_log(s)
    return old


# ---------------------------------------------------------------------------------------------------
# 5. The order at infinity
# ---------------------------------------------------------------------------------------------------

stats = Counter()
PRECISIONS = (4, 8, 14)


def subtrees(t, seen=None):
    seen = {} if seen is None else seen
    if t not in seen:
        seen[t] = None
        for a in t.den + t.num:
            subtrees(a, seen)
    return seen


@lru_cache(maxsize=None)
def simplest_conjugate(h: Tree) -> Tree:
    """A conjugate k~ h k of small complexity.  The orders are invariant under conjugation."""
    best = h
    while True:
        cands = set()
        if best.num:
            cands.add(bracket(*best.num))
        if best.den:
            cands.add(bracket(*best.den))
        for x in best.num + best.den:
            cands.add(x)
        new = best
        for k in sorted(cands, key=lambda t: t.id):
            for c in (k, ~k):
                x = mul(mul(~c, best), c)
                if x.n < new.n:
                    new = x
        if new is best:
            return best
        best = new


@lru_cache(maxsize=None)
def quotient(f: Tree, g: Tree) -> Tree:
    """A conjugate of f~ g of small complexity; it is larger than 1 if and only if f < g."""
    return min((simplest_conjugate(mul(~f, g)), simplest_conjugate(mul(g, ~f))), key=lambda t: t.n)


def bases(trees):
    """Changes of the variable y = h(z) that are tried."""
    out = [ONE]
    seen: dict = {}
    for t in sorted(trees, key=lambda t: t.n):
        subtrees(t, seen)
    for t in seen:
        if t.den:
            for h in (bracket(*t.den), ~t):
                if h not in out:
                    out.append(h)
    return out[:8]


def _dominated(small, large, bound) -> bool:
    """There is an injective map from `small` to `large` that maps every tree to a larger one.
    Only comparisons of a complexity below `bound` are used."""
    if len(small) > len(large):
        return False
    edge = []
    for a in small:
        row = []
        for j, b in enumerate(large):
            h = quotient(a, b)
            r = _sign(h) if h.n < bound else None
            if r == 1:
                row.append(j)
        if not row:
            return False
        edge.append(row)
    match: dict = {}

    def augment(i, seen):
        for j in edge[i]:
            if j not in seen:
                seen.add(j)
                if j not in match or augment(match[j], seen):
                    match[j] = i
                    return True
        return False
    return all(augment(i, set()) for i in range(len(small)))


@lru_cache(maxsize=None)
def _sign(h: Tree):
    """1, 0, -1 if h is larger than, equal to, smaller than 1 at infinity; an `Undecided` otherwise."""
    u = Counter(h.num)
    u.subtract(Counter(h.den))
    pos = [t for t, c in u.items() for _ in range(c)]
    neg = [t for t, c in u.items() for _ in range(-c)]
    if not neg:
        return 1 if pos else 0
    if not pos:
        return -1
    if _dominated(neg, pos, h.n):
        stats["pairs"] += 1
        return 1
    if _dominated(pos, neg, h.n):
        stats["pairs"] += 1
        return -1
    r = prove(h, 3)
    if r:
        stats["rules, depth 3"] += 1
        return r
    reason = None
    items = [(t, c) for t, c in u.items() if c]
    for N in PRECISIONS:
        for k in bases([t for t, _ in items]):
            TS.N = N
            try:
                logs = [eval_log(mul(t, k), LNZ) for t, _ in items]
                _, s = quotients(logs, [c for _, c in items])
                r = c_sign(s.lead()[1])
                stats[f"expansion, {N} terms"] += 1
                return r
            except Undecided as e:
                reason = reason or e
    r = prove(h, 5)
    stats["rules, depth 5" if r else "undecided"] += 1
    return r or Undecided(str(reason))


# ---------------------------------------------------------------------------------------------------
# 6. Proofs with simple rules
# ---------------------------------------------------------------------------------------------------
#
# The rules are those of `Cert` in ArborescentNumbers/Algorithm/Infinity.lean, which are proved to be sound
# there.  A goal is a statement about sum(P) - sum(N) for large arguments.  `G` contains differences that
# are assumed to be bounded above.  `k` bounds the depth of the proof.

_proofs: dict = {}


def _remember(rule):
    def wrapped(k, *goal):
        key = (rule.__name__,) + goal
        old = _proofs.get(key)
        if old is not None and (old[1] or old[0] >= k):
            return old[1]
        v = rule(k, *goal)
        _proofs[key] = (k, v)
        return v
    return wrapped


def _cancel(P, N):
    P, N = Counter(P), Counter(N)
    c = P & N
    return tuple(sorted((P - c).elements(), key=lambda t: t.id)), \
        tuple(sorted((N - c).elements(), key=lambda t: t.id))


def _match(N, P, rel) -> bool:
    """There is an injective map from N to P with rel(n, p) for all pairs."""
    if len(N) > len(P):
        return False
    edge = []
    for n in N:
        edge.append([j for j, p in enumerate(P) if rel(n, p)])
        if not edge[-1]:
            return False
    match: dict = {}

    def augment(i, seen):
        for j in edge[i]:
            if j not in seen:
                seen.add(j)
                if j not in match or augment(match[j], seen):
                    match[j] = i
                    return True
        return False
    return all(augment(i, set()) for i in range(len(N)))


@_remember
def _larger(k, h):
    """h > 1"""
    if h is ONE or k <= 0:
        return False
    P, N = _cancel(h.num, h.den)
    return bool(P) and (_match(N, P, lambda n, p: n is p or _larger(k - 1, quotient(n, p)))
                        or _unbounded(k, P, N, ()))


@_remember
def _dominates(k, P, N, G):
    """sum(P) - sum(N) tends to infinity, because one element of P dominates."""
    P, N = _cancel(P, N)
    if not P or not N:
        return bool(P)
    if k <= 0:
        return False
    for j, p in enumerate(P):
        rest = [n for n in N if not _negligible(k - 1, n, p, G)]
        if _match(rest, P[:j] + P[j + 1:], lambda n, q: n is q or _larger(k - 1, quotient(n, q))):
            return True
    return False


@_remember
def _unbounded(k, P, N, G):
    """sum(P) - sum(N) tends to infinity.  This may be proved under the assumption that it is bounded."""
    if _dominates(k, P, N, G):
        return True
    if k <= 0:
        return False
    if any(_dominates(k, P + p, N + n, G) for p, n in G):
        return True
    return not G and _dominates(k, P + P, N + N, ((P, N),))


@_remember
def _negligible(k, a, b, G):
    """log(a) / log(b) tends to 0."""
    if a is b or k <= 0:
        return False
    s = mul(b, ~a)
    if s.n > 40:
        return False
    for t in (ONE, bracket(*s.den), ~s, ~bracket(*s.num), bracket(*s.num)):
        x, y, c = t, mul(s, t), mul(~a, t)
        if _unbounded(k - 1, tuple(y.num) + tuple(mul(d, x) for d in x.den),
                      tuple(x.num) + tuple(mul(d, y) for d in y.den),
                      tuple((tuple(mul(q, c) for q in p), tuple(mul(q, c) for q in n)) for p, n in G)):
            return True
    return False


def prove(h: Tree, depth: int) -> int:
    """1 or -1 if there is a proof that h is larger or smaller than 1 at infinity, otherwise 0."""
    if _larger(depth, h):
        return 1
    if _larger(depth, ~h) or _larger(depth, simplest_conjugate(~h)):
        return -1
    return 0


def compare_at_infinity(f: Tree, g: Tree) -> int:
    """-1, 0, 1 for f <_inf g, f = g, f >_inf g.  Raises Undecided if no answer is certain."""
    r = _sign(quotient(f, g))
    if isinstance(r, Undecided):
        raise Undecided(str(r))
    return -r


def main(argv):
    if len(argv) != 3:
        print(__doc__)
        return 2
    f, g = parse(argv[1]), parse(argv[2])
    print(f"f = {f}   (reduced form, size {f.size()})")
    print(f"g = {g}   (reduced form, size {g.size()})")
    sym = {-1: "<", 0: "=", 1: ">"}
    print(f"close to 1:  f {sym[compare_at_one(f, g)]} g")
    try:
        print(f"infinity:    f {sym[compare_at_infinity(f, g)]} g")
    except Undecided as e:
        print(f"infinity:    undecided ({e})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
