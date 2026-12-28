#!/usr/bin/env python3
"""Search for a derivation of f < g in the smallest coppice order with 1 < 2 on the fractional trees.

    python3 derive.py '[2~]~*[2]' '[2~*[2]]'         prints a derivation, or says that none was found
    python3 derive.py ../tests/large-pairs.txt       tries all lines `f ; g ; <` and `f ; g ; >` of a file
    python3 derive.py --check ../tests/derivations.txt    checks the derivations of a file

The derivations have steps of five kinds.  Here {a1,...,ak} + p is the tree a1 + (... + (ak + p)).

  sum        {a1,...,ak} + p < {b1,...,bk,...,bn} + q   if p <= q and ai <= bi for i <= k.
             This uses that y < b + y for all b, y (theorem `FracTree.smallestLt_add`).
  cancel     p < q   if c*p < c*q
  inverse    b~ < a~   if a < b
  transitive
  shift      p < q   if w + p <= v + q and p*w~*v < q    (theorem `IsCoppiceOrder.lt_of_add_le_add`)

The search is a heuristic and does not use `shift`: if it finds nothing, this does not mean that f < g is
false in the smallest order.  But each derivation that is found is checked by `check`, which is independent
of the search.  For f < g to be true it is necessary that `arborder -u` gives `<`.

This program is not verified.
"""
from __future__ import annotations

import argparse
import multiprocessing
import os
import sys
import time
from collections import Counter

from arborder import ONE, Tree, bracket, mul, parse


def add(xs, p: Tree) -> Tree:
    """{x1,...,xk} + p"""
    for x in xs:
        p = x + p
    return p


# ---------------------------------------------------------------------------------------------------
# 1. Derivations
# ---------------------------------------------------------------------------------------------------

# A derivation is a list of steps ((x, y), reason) for x < y.  The reasons are
#   ("sum", V, p, W, q)    x = V + p, y = W + q, and V[i] <= W[i] for i < len(V)
#   ("cancel", c)          c*x < c*y
#   ("inverse",)           y~ < x~
#   ("transitive", z)      x < z and z < y
#   ("shift", w, v)        w + x <= v + y and x*w~*v < y

def premises(step):
    """The inequalities that a step uses."""
    (x, y), (kind, *data) = step
    if kind == "sum":
        V, p, W, q = data
        return [(a, b) for a, b in [(p, q), *zip(V, W)] if a is not b]
    if kind == "cancel":
        return [(data[0] * x, data[0] * y)]
    if kind == "inverse":
        return [(~y, ~x)]
    if kind == "shift":
        w, v = data
        return [(a, b) for a, b in [(w + x, v + y), (x * ~w * v, y)] if a is not b]
    return [(x, data[0]), (data[0], y)]


def check(steps, f: Tree, g: Tree) -> bool:
    """Is this a derivation of f < g?"""
    known = set()
    for step in steps:
        (x, y), (kind, *data) = step
        if kind not in ("sum", "cancel", "inverse", "transitive", "shift"):
            return False
        if kind == "shift" and x * ~data[0] * data[1] is y:
            return False
        if kind == "sum":
            V, p, W, q = data
            if x is y or len(V) > len(W) or add(V, p) is not x or add(W, q) is not y:
                return False
        if not all(u in known for u in premises(step)):
            return False
        known.add((x, y))
    return (f, g) in known


def show(steps) -> str:
    """The derivation as a text with numbered lines."""
    number = {}
    lines = []
    for step in steps:
        (x, y), (kind, *data) = step
        used = ", ".join(f"({number[u]})" for u in dict.fromkeys(premises(step)))
        if kind == "sum":
            V, p, W, q = data
            text = " < ".join("{" + ",".join(map(str, U)) + "} + " + str(r) for U, r in ((V, p), (W, q)))
        elif kind == "cancel":
            text = f"cancel {data[0]}"
        elif kind == "shift":
            text = f"shift w={data[0]} v={data[1]}"
        else:
            text = kind
        number[x, y] = len(lines) + 1
        lines.append(f"({len(lines) + 1}) {x} < {y}    [{text}{'; ' + used if used else ''}]")
    return "\n".join(lines)


def read_derivations(file):
    """The derivations of a file as pairs (f, g), steps.

    A derivation begins with the line `f < g`.  Then each step x < y is a line `x ; y ; kind ; data ...`.  The trees of
    a list are separated by blanks.
    """
    result = []
    for line in file:
        if not line.strip():
            continue
        if ";" not in line:
            f, g = map(parse, line.split("<"))
            result.append(((f, g), []))
            continue
        x, y, kind, *data = (u.strip() for u in line.split(";"))
        if kind == "sum":
            data = [[parse(t) for t in u.split()] if i % 2 == 0 else parse(u) for i, u in enumerate(data)]
        else:
            data = map(parse, data)
        result[-1][1].append(((parse(x), parse(y)), (kind, *data)))
    return result


# ---------------------------------------------------------------------------------------------------
# 2. The search
# ---------------------------------------------------------------------------------------------------

def subtrees(*trees):
    """All parts of the trees, without repetition."""
    seen = {}

    def visit(t):
        if t not in seen:
            seen[t] = None
            for x in t.den + t.num:
                visit(x)
    for t in trees:
        visit(t)
    return list(seen)


def matching(V, W, le):
    """W in an order with V[i] <= W[i] for i < len(V), or None."""
    if len(V) > len(W):
        return None
    partner = {}

    def augment(i, seen):
        for j in range(len(W)):
            if j not in seen and le(V[i], W[j]):
                seen.add(j)
                if j not in partner or augment(partner[j], seen):
                    partner[j] = i
                    return True
        return False
    for i in range(len(V)):
        if not augment(i, set()):
            return None
    of = {i: j for j, i in partner.items()}
    return [W[of[i]] for i in range(len(V))] + [W[j] for j in range(len(W)) if j not in partner]


class Sums:
    """Representations t = V + p of the trees t of a finite set, and products t = c*p."""

    def __init__(self, trees, right, bound):
        """For the brackets c = [A] in `trees` and p in `right`: c*p = A*p + p, if it is not too large."""
        self.sums, self.products, elements = {}, {}, set()

        def new(t, V, p):
            key = (tuple(sorted(x.id for x in V)), p.id)
            self.sums.setdefault(t, {}).setdefault(key, (V, p))
            elements.update(V, (t, p))

        def product(c, p, t):
            self.products.setdefault(c, {})[p] = t

        for p in right:
            elements.add(p)
            for u in trees:
                if u is ONE:
                    continue
                den, num, up = bracket(*u.den), bracket(*u.num), u * p
                if u.den and (t := den * p).n <= bound:
                    new(t, [a * p for a in u.den], p)
                    product(den, p, t)
                if (t := num * p).n <= bound:         # u = [A]~[B], so [B]*p = [A]*(u*p)
                    new(t, [b * p for b in u.num], p)
                    new(t, [a * up for a in u.den], up)
                    product(num, p, t)
                    product(den, up, t)
        self.elements = sorted(elements.union(~t for t in trees), key=lambda t: (t.n, t.id))
        for t in self.elements:
            self.sums.setdefault(t, {})[(), t.id] = ([], t)
        for _ in range(2):
            self.regroup()

    def regroup(self):
        """t = V1 + (V2 + p) and V2 + p = W + q give t = (V1 and W) + q."""
        by_summand = {}
        for z in self.elements:
            for V, p in self.sums[z].values():
                if V:
                    by_summand.setdefault(p, []).append((Counter(V), z))
        found = []
        for t in self.elements:
            for V, p in self.sums[t].values():
                C = Counter(V)
                for V2, z in by_summand.get(p, []) + [(Counter(), p)]:
                    if z is not t and all(C[x] >= n for x, n in V2.items()):
                        rest = list((C - V2).elements())
                        found += [(t, rest + W, q) for W, q in self.sums[z].values()
                                  if q is not p and len(rest) + len(W) <= 5]
        for t, V, q in found:
            self.sums[t].setdefault((tuple(sorted(x.id for x in V)), q.id), (V, q))


def closure(S: Sums, f: Tree, g: Tree, end: float) -> dict:
    """Apply the rules to the elements of S until f < g appears or nothing new appears."""
    lt = {}
    inside = set(S.elements)

    def le(a, b):
        return a is b or (a, b) in lt

    def by_sums(x, y):
        for V, p in S.sums[x].values():
            for W, q in S.sums[y].values():
                if le(p, q):
                    W2 = matching(V, W, le)
                    if W2 is not None:
                        return "sum", V, p, W2, q
        return None

    size = -1
    while size < len(lt) and (f, g) not in lt and time.monotonic() < end:
        size = len(lt)
        for x in S.elements:
            for y in S.elements:
                if x is not y and (x, y) not in lt:
                    reason = by_sums(x, y)
                    if reason:
                        lt[x, y] = reason
        for c, products in S.products.items():
            for p in products:
                for q in products:
                    if p is not q and (p, q) not in lt and (products[p], products[q]) in lt:
                        lt[p, q] = ("cancel", c)
        for a, b in list(lt):
            if ~a in inside and ~b in inside and (~b, ~a) not in lt:
                lt[~b, ~a] = ("inverse",)
        for a, b in list(lt):
            for z in S.elements:
                if (b, z) in lt and (a, z) not in lt:
                    lt[a, z] = ("transitive", b)
    return lt


def extract(lt: dict, f: Tree, g: Tree):
    """The steps that are needed for f < g."""
    steps, done = [], set()

    def visit(u):
        if u not in done:
            done.add(u)
            for v in premises((u, lt[u])):
                visit(v)
            steps.append((u, lt[u]))
    visit((f, g))
    return steps


def derive(f: Tree, g: Tree, seconds: float = 5):
    """A derivation of f < g, or None.  The time is a limit for each of the four attempts."""
    for bound, rounds in ((60, 1), (90, 2)):
        for x, y in ((f, g), (~g, ~f)):
            end = time.monotonic() + seconds
            trees = subtrees(y, x)
            right = list(dict.fromkeys([ONE, x, y] + trees))
            for k in range(rounds):
                S = Sums(trees, right, bound)
                lt = closure(S, x, y, end)
                if (x, y) in lt:
                    steps = extract(lt, x, y)
                    if x is not f:
                        steps.append(((f, g), ("inverse",)))
                    assert check(steps, f, g)
                    return steps
                more = [t for t in S.elements if t.n <= bound]
                right = sorted(set(right).union(more), key=lambda t: (t.n, t.id))[:14 + 10 * k]
    return None


# ---------------------------------------------------------------------------------------------------

def _try(args):
    f, g, seconds = args
    return derive(parse(f), parse(g), seconds) is not None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seconds", type=float, default=5, help="limit for each attempt (default 5)")
    parser.add_argument("input", nargs="+", metavar="f g | file")
    parser.add_argument("--check", action="store_true", help="check the derivations of a file")
    args = parser.parse_args()
    if args.check:
        with open(args.input[0]) as file:
            derivations = read_derivations(file)
        wrong = [f"{f} < {g}" for (f, g), steps in derivations if not check(steps, f, g)]
        print(*wrong, f"{len(derivations)} derivations, {len(wrong)} wrong", sep="\n")
        return 1 if wrong else 0
    if len(args.input) == 2:
        f, g = map(parse, args.input)
        steps = derive(f, g, args.seconds)
        print(show(steps) if steps else f"no derivation of {f} < {g} found")
        return 0 if steps else 1
    if len(args.input) > 2:
        parser.error("two trees or one file expected")
    jobs = []
    with open(args.input[0]) as file:
        for line in file:
            f, g, result = (x.strip() for x in line.split(";"))
            if result in ("<", ">"):
                jobs.append((f, g, args.seconds) if result == "<" else (g, f, args.seconds))
    failed = 0
    with multiprocessing.Pool(os.cpu_count()) as pool:
        for (f, g, _), found in zip(jobs, pool.imap(_try, jobs)):
            if not found:
                failed += 1
                print(f"{f} ; {g} ; <", flush=True)
    print(f"{len(jobs)} pairs, {failed} without a derivation", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
