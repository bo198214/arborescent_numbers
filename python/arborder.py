#!/usr/bin/env python3
"""Compute the two linear orders on the fractional trees F.

  <_1    the order by the values of the functions close to 1      (thesis, Def. 44 with a = 1)
  <_inf  the order by the values of the functions for large x     (thesis, Def. 18), only for trees
         without inverses

Input syntax:  1, 2 (= 1+1), [a,b,...] (= a+(b+(...+1))), a+b, a*b, a~ (inverse), parentheses.
The sum + is the operation (f+g)(x) = g(x)^f(x).  It is not associative, so a+b+c is refused.

    python3 arborder.py '1+2' '2+1'

Method
  1. Equality.  Every tree has a unique reduced form [A]~[B] with multisets A, B of reduced trees
     (thesis, 5.3.1).  `mul` is the reducing multiplication defined there.
  2. Reduction to sums.  In the coordinate y = ln x the tree [b1,...,bk] is y*exp(b1+...+bk).  If
     f~g = [A]~[B], then f < g if and only if sum(A) < sum(B).
  3. Order at 1.  Compare the power series of the two sums, with exact rational coefficients.  This
     always ends, because different trees have different series (theorem `FracTree.injective_formal`).
  4. Order at infinity, only for trees without inverses.  The greatest element of the difference of the
     multisets decides (thesis, Def. 17; theorem `AddTree.cmpAtInfty_spec`).

This program is not verified.  The verified programs are in ArborescentNumbers/Algorithm/Word.lean; they are
compiled to the executable `arborder` (see Arborder.lean).
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from functools import cmp_to_key, lru_cache

sys.setrecursionlimit(20000)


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
# 3. The order at infinity on the trees without inverses
# ---------------------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def inverse_free(t: Tree) -> bool:
    return not t.den and all(map(inverse_free, t.num))


@lru_cache(maxsize=None)
def _compare(f: Tree, g: Tree) -> int:
    if f is g:
        return 0
    a, b = (sorted(t.num, key=cmp_to_key(_compare), reverse=True) for t in (f, g))
    for x, y in zip(a, b):
        if x is not y:
            return _compare(x, y)
    return -1 if len(a) < len(b) else 1


def compare_at_infinity(f: Tree, g: Tree) -> int:
    """-1, 0, 1 for f <_inf g, f = g, f >_inf g.  Unless f = g the trees must not contain inverses."""
    if f is not g and not (inverse_free(f) and inverse_free(g)):
        raise ValueError("only trees without inverses are compared")
    return _compare(f, g)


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
    except ValueError as e:
        print(f"infinity:    not compared: {e}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
