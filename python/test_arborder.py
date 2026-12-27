#!/usr/bin/env python3
"""Tests of arborder.py: algebraic laws, independent numerical values, linear order.

    python3 test_arborder.py [bound for the complexity n] [seconds]
"""
import itertools
import math
import random
import signal
import sys
import time
from collections import Counter
from functools import lru_cache

import mpmath as mp

import arborder as A
from arborder import ONE, bracket, compare_at_infinity, compare_at_one, difference, inverse_free

mp.mp.dps = 40


@lru_cache(maxsize=200000)
def log_float(t, L):
    """ln t(p) for ln p = L and its derivative, in floating point numbers."""
    def add(xs, L):
        r, d = L, 1.0
        for x in xs:
            v, dv = log_float(x, L)
            e = math.exp(v)
            r += e
            d += e * dv
        return r, d
    r, dr = add(t.num, L)
    if not t.den:
        return r, dr

    def value(q):
        try:
            return add(t.den, q)
        except OverflowError:
            return None
    # The function is increasing.  Bracket the zero, then Newton steps, and bisection if they are slow.
    hi, w = r, 1.0
    while True:
        lo = hi - w
        v = value(lo)
        if v is not None and v[0] <= r:
            break
        hi, w = lo, 2 * w
    q, target, slow = (lo + hi) / 2, math.asinh(r), 0
    for _ in range(200):
        v = value(q)
        old = hi - lo
        if v is None or v[0] > r:
            hi = q
        else:
            lo = q
        new = (lo + hi) / 2
        if v is not None:
            # Newton step for asinh(v(q)) = asinh(r)
            step = (math.asinh(v[0]) - target) * math.hypot(1.0, v[0]) / v[1]
            if abs(step) < 1e-14 * (1 + abs(q)):
                return q, dr / v[1]
            if slow < 2 and lo < q - step < hi:
                new = q - step
        slow = slow + 1 if hi - lo > old / 2 else 0
        slow = 0 if slow > 2 else slow
        if new in (lo, hi):
            break
        q = new
    return lo, dr / value(lo)[1]


@lru_cache(maxsize=200000)
def log_exact(t, L):
    """The same with 40 digits: Newton's method, which starts with the floating point value."""
    def add(xs, L):
        r, d = L, mp.mpf(1)
        for x in xs:
            v, dv = log_exact(x, L)
            if v > 10 ** 6:
                raise OverflowError
            e = mp.exp(v)
            r += e
            d += e * dv
        return r, d
    r, dr = add(t.num, L)
    if not t.den:
        return r, dr
    q = mp.mpf(log_float(t, float(L))[0])
    for _ in range(20):
        v, d = add(t.den, q)
        step = (mp.asinh(v) - mp.asinh(r)) * mp.hypot(1, v) / d
        q -= step
        if abs(step) < mp.mpf(10) ** -15 * (1 + abs(q)):
            return q, dr / d
    raise ArithmeticError("no convergence")


def log_value(t, L):
    return log_exact(t, mp.mpf(L))[0]


class TimeLimit(Exception):
    pass


def _alarm(*_):
    raise TimeLimit


def numeric_sign(u, points, limit=0.4):
    """(L, sign of sum(c*t(p)) at ln p = L) for the first of the points that can be computed in time;
    the sign is 0 if none can be computed or if the value is not reliable."""
    signal.signal(signal.SIGALRM, _alarm)
    for L in points:
        signal.setitimer(signal.ITIMER_REAL, limit)
        try:
            return L, _numeric_sign(u, mp.mpf(L))
        except (OverflowError, ArithmeticError, TimeLimit):
            continue
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    return None, 0


def _numeric_sign(u, L):
    logs = [(log_value(t, L), c) for t, c in u.items()]
    m = max(l for l, _ in logs)
    s = sum(c * mp.exp(l - m) for l, c in logs if l - m > -300)
    return 0 if abs(s) < mp.mpf(10) ** -20 else (1 if s > 0 else -1)


def all_trees(nmax):
    """All reduced trees with n <= nmax."""
    by = {1: [ONE]}
    seen = {ONE}
    for n in range(2, nmax + 1):
        smaller = [t for k in range(1, n) for t in by[k]]
        new = []

        def choose(rest, start):
            if rest == 0:
                yield ()
                return
            for i in range(start, len(smaller)):
                if smaller[i].n <= rest:
                    for tail in choose(rest - smaller[i].n, i):
                        yield (smaller[i],) + tail
        for k in range(n):
            for d in choose(k, 0):
                for e in choose(n - 1 - k, 0):
                    # the reduced form of [d]~[e]
                    t = A.mul(~bracket(*d), bracket(*e))
                    if t.n == n and t not in seen:
                        seen.add(t)
                        new.append(t)
        by[n] = new
    return by


def inverse_free_trees(nmax):
    """All trees without inverses with n <= nmax."""
    out = [ONE]
    for n in range(2, nmax + 1):
        smaller = list(out)

        def choose(rest, start):
            if rest == 0:
                yield ()
            for i in range(start, len(smaller)):
                if smaller[i].n <= rest:
                    for tail in choose(rest - smaller[i].n, i):
                        yield (smaller[i],) + tail
        out += [bracket(*xs) for xs in choose(n - 1, 0)]
    return out


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 40
    rnd = random.Random(1)
    by = all_trees(nmax)
    T = [t for ts in by.values() for t in ts]
    print("trees by complexity:", {n: len(ts) for n, ts in by.items()})

    # 1. algebraic laws and the size homomorphism
    small = [t for t in T if t.n <= 4]
    for _ in range(1500):
        a, b, c = (rnd.choice(small) for _ in range(3))
        assert (a * b) * c is a * (b * c)
        assert a * ~a is ONE and ~(a * b) is ~b * ~a
        assert (a + b) * c is a * c + b * c
        assert a + (b + c) is b + (a + c)
        assert (a + b).size() == a.size() + b.size() and (a * b).size() == a.size() * b.size()
        assert A.parse(str(a * b)) is a * b
    print("laws: ok")

    # 2. the reduced form represents the same function, and different forms different functions
    t0 = time.time()
    while time.time() - t0 < 5:
        a, b = rnd.choice(small[:9]), rnd.choice(small[:9])
        L = mp.mpf(rnd.uniform(-2, 0.5))
        try:
            assert abs(log_value(a * b, L) - log_value(a, log_value(b, L))) < mp.mpf(10) ** -25
        except OverflowError:
            pass
    print("reduced products agree numerically: ok")

    # 3. both orders against numerical values
    def check(name, pairs, compare, combination, points):
        t0 = time.time()
        done = checked = 0
        bad = []
        every = max(1, len(pairs) // 500)
        for f, g in pairs:
            if time.time() - t0 > seconds:
                break
            r = compare(f, g)
            assert r != 0 and compare(g, f) == -r
            if done % every == 0:
                L, s = numeric_sign(combination(f, g), points)
                if s:
                    checked += 1
                    if s != -r:
                        bad.append((f, g, L, r, s))
            done += 1
        print(f"{name}: {done} of {len(pairs)} pairs, {checked} numerical checks, contradictory: {len(bad)}")
        for x in bad[:8]:
            print("  ", *x)

    pairs = list(itertools.combinations(T, 2))
    rnd.shuffle(pairs)
    check("order at 1", pairs, compare_at_one, difference, (-30, -20))
    free = inverse_free_trees(nmax + 2)
    assert {t for t in T if inverse_free(t)} == {t for t in free if t.n <= nmax}
    pairs = list(itertools.combinations(free, 2))
    rnd.shuffle(pairs)
    check("order at infinity", pairs, compare_at_infinity, lambda f, g: Counter({f: -1, g: 1}),
          (1e100, 1e30, 1e12, 1e5, 1000, 50, 5))

    # 4. transitivity of the order at infinity
    for a, b, c in itertools.permutations(free[:20], 3):
        if compare_at_infinity(a, b) < 0 and compare_at_infinity(b, c) < 0:
            assert compare_at_infinity(a, c) < 0, (a, b, c)
    print("transitivity: ok")


if __name__ == "__main__":
    main()
