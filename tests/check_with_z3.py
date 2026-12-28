#!/usr/bin/env python3
"""Compute the uniform order with the solver Z3 and compare with small-pairs.txt and large-pairs.txt.

    pip install z3-solver
    python3 tests/check_with_z3.py [file ...]

This is independent of the program `arborder` and its proof.  For f < g to be false there must be an
increasing function G > 0 such that the value of f at 0 is at least the value of g, where
(f + g)(x) = g(x) + G(f(x)).  Only finitely many values G(u) occur, so this is a question about linear
inequalities.  The parser and the reduced tree fractions are those of python/arborder.py.
"""
import multiprocessing
import os
import sys
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "python")]

from arborder import ONE, parse  # noqa: E402
from check_uniform import read_pairs  # noqa: E402


class Values:
    """The values of trees at real numbers, for an unknown function G."""

    def __init__(self):
        self.solver, self.table, self.known = z3.Solver(), [], {}

    def g(self, u):
        """G(u)"""
        for v, y in self.table:
            if v.eq(u):
                return y
        z = z3.Real(f"g{len(self.table)}")
        self.solver.add(z > 0)
        for v, y in self.table:
            self.solver.add(z3.Implies(v < u, y < z), z3.Implies(u < v, z < y), z3.Implies(u == v, y == z))
        self.table.append((u, z))
        return z

    def value(self, t, p):
        """The value q of t = [A]~[B] at p:  q + sum of G(a(q)) = p + sum of G(b(p))"""
        if t is ONE:
            return p
        key = t.id, p.get_id()
        if key not in self.known:
            q = z3.Real(f"q{len(self.known)}")
            self.known[key] = q
            right = p + sum(self.g(self.value(b, p)) for b in t.num)
            left = q + sum(self.g(self.value(a, q)) for a in t.den)
            self.solver.add(left == right)
        return self.known[key]


def less(f, g):
    """Is f < g in the uniform order?"""
    v = Values()
    v.solver.set("timeout", 20000)
    zero = z3.Real("zero")
    v.solver.add(zero == 0, v.value(f, zero) >= v.value(g, zero))
    answer = v.solver.check()
    if answer == z3.unknown:
        raise RuntimeError(f"no answer of Z3 for {f} < {g}")
    return answer == z3.unsat


def compare(pair):
    f, g = map(parse, pair[:2])
    return "=" if f is g else "<" if less(f, g) else ">" if less(g, f) else "<>"


def main():
    wrong = 0
    for path in sys.argv[1:] or [HERE / "small-pairs.txt", HERE / "large-pairs.txt"]:
        pairs = read_pairs(path)
        with multiprocessing.Pool(os.cpu_count()) as pool:
            results = pool.map(compare, pairs, chunksize=8)
        bad = [(x, r) for x, r in zip(pairs, results) if r != x[2]]
        print(f"{Path(path).name}: {len(pairs) - len(bad)} of {len(pairs)} pairs agree, {len(bad)} differ")
        for (f, g, expected), r in bad:
            print(f"  {f} ; {g}: expected {expected}, result {r}")
        wrong += len(bad)
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
