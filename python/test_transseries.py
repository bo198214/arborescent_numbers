#!/usr/bin/env python3
"""Tests of transseries.py: known expansions, the exponentiality, arborder.py, and numerical values.

    python3 test_transseries.py [bound for the complexity n] [seconds] [seed]
"""
import itertools
import random
import sys
import time
from collections import Counter

import mpmath as mp

from arborder import bracket, compare_at_infinity, inverse_free, parse
from test_arborder import all_trees, inverse_free_trees, log_value
from transseries import compare, expand, exponentiality, value_sign


def u(n):
    return parse("[2]~[" + ",".join(["2"] * n) + "]")


def known_cases():
    assert expand(parse("[1]~[1,1]"), count=3) == "2*y - 0.69314718056 + 0.34657359028*y^(-1) + ..."
    assert expand(parse("[[1],1]")) == "exp(exp(y)*y)*exp(y)*y"
    assert expand(u(2), count=3) == "y + 0.69314718056 - 0.69314718056*y^(-1) + ..."
    assert expand(parse("2~"), count=3) == "ln(y) - ln(ln(y)) + ln(y)^(-1)*ln(ln(y)) + ..."

    f = parse("[1]~[1,1]")
    r = compare(bracket(f), parse("[1,1]"))
    assert r.sign == -1 and r.lead == "-0.69314718056" and not r.assumed

    # All powers of 1/y cancel.  The leading terms are -(m-1)*ln(n)/(m*n)*y^-2*exp(-y).
    for m, n in ((2, 3), (3, 2)):
        r = compare(bracket(u(m) * u(n)), bracket(u(m * n)))
        c = mp.nstr(-(m - 1) * mp.log(n) / (m * n), 12)
        assert r.sign == -1 and r.lead == f"{c}*exp(-1*y)*y^(-2)" and r.assumed == ["the coefficient of exp(y)^0 in D"]
        assert compare(u(m) * u(n), u(m * n)).sign == -1
    r = compare(bracket(u(3) * u(2)), bracket(u(2) * u(3)))
    assert r.sign == -1 and compare(u(3) * u(2), u(2) * u(3)).sign == -1

    assert compare(f, f).sign == 0
    r = compare(bracket(u(2) * u(3)), bracket(u(6)), seconds=0)
    assert r.sign is None and r.reason == "time limit"


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 40
    rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    known_cases()
    print("known expansions: ok")

    # The transseries against the proved order on the trees without inverses
    pairs = list(itertools.combinations(inverse_free_trees(6), 2))
    for f, g in pairs:
        r = compare(f, g, shortcut=False)
        assert r.sign == compare_at_infinity(f, g) and not r.assumed, (f, g, r)
        if exponentiality(f) != exponentiality(g):
            assert compare(f, g).sign == r.sign, (f, g, r)
    print(f"trees without inverses: {len(pairs)} pairs ok")

    trees = [t for ts in all_trees(nmax).values() for t in ts]
    for t in trees[:40]:
        for v in trees[:40]:
            x, y = log_value(t, mp.log(3)), log_value(v, mp.log(3))
            if abs(x - y) > mp.mpf(10) ** -12:
                assert value_sign(t, v, 3, seconds=1) in (None, 1 if x > y else -1), (t, v)      # None: too large
    print("two programs for the values: ok")

    # Random pairs with inverses, against the exponentiality and against values at large points.  A
    # different sign of the values is not necessarily an error, because the point can be too small.
    count, bad, t0 = Counter(), [], time.time()
    while time.time() - t0 < seconds:
        f, g = rnd.sample(trees, 2)
        same = exponentiality(f) == exponentiality(g)
        if (inverse_free(f) and inverse_free(g)) or (not same and rnd.random() < 0.8):
            continue
        r = compare(f, g, terms=5, seconds=5, shortcut=False)
        count["pairs"] += 1
        if r.sign is None:
            count["undecided"] += 1
            continue
        count["with assumptions"] += bool(r.assumed)
        if not same:
            count["checked with the exponentiality"] += 1
            assert compare(f, g).sign == r.sign, (f, g, r)
        for y in (10 ** 6, 1000, 100, 30):
            v = value_sign(f, g, y, 160, seconds=1)
            if v:
                count["checked with values"] += 1
                if v != r.sign:
                    bad.append((f, g, y, r))
                break
    print("random pairs:", dict(count), "different sign of the values:", len(bad))
    for x in bad[:8]:
        print("  ", *x)


if __name__ == "__main__":
    main()
