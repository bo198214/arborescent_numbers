#!/usr/bin/env python3
"""Compare the results of `arborder -u` with the files small-pairs.txt and large-pairs.txt.

    lake build arborder
    python3 tests/check_uniform.py [--seconds LIMIT] [file ...]

Each line of a file has the form `f ; g ; result`, where the result is <, =, > or <> (not comparable).
Pairs that need more than LIMIT seconds (default 2) are counted, but not compared.
"""
import argparse
import os
import select
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import local

HERE = Path(__file__).resolve().parent
PROGRAM = HERE.parent / ".lake" / "build" / "bin" / "arborder"


def read_pairs(path):
    """The lines of a file as triples (f, g, result)."""
    lines = Path(path).read_text().splitlines()
    return [tuple(x.strip() for x in line.split(";")) for line in lines if line.strip()]


class Runner:
    """One process `arborder -u` for each thread; it is started again after a time-out."""

    def __init__(self, seconds):
        self.seconds, self.thread = seconds, local()

    def __call__(self, f, g):
        """The result for f and g, or None after a time-out."""
        p = getattr(self.thread, "process", None)
        if p is None:
            p = self.thread.process = subprocess.Popen(
                [PROGRAM, "-u"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        p.stdin.write(f"{f} ; {g}\n")
        p.stdin.flush()
        if not select.select([p.stdout], [], [], self.seconds)[0]:
            p.kill()
            p.communicate()
            self.thread.process = None
            return None
        answer = p.stdout.readline().split(";")
        if len(answer) != 4:
            raise RuntimeError(f"no answer for {f} ; {g}")
        return answer[2].strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seconds", type=float, default=2, metavar="LIMIT")
    parser.add_argument("files", nargs="*", default=[HERE / "small-pairs.txt", HERE / "large-pairs.txt"])
    args = parser.parse_args()
    if not PROGRAM.exists():
        sys.exit("first build the program: lake build arborder")
    wrong = 0
    for path in args.files:
        pairs = read_pairs(path)
        run = Runner(args.seconds)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            results = list(pool.map(lambda x: run(x[0], x[1]), pairs))
        late = results.count(None)
        bad = [(x, r) for x, r in zip(pairs, results) if r is not None and r != x[2]]
        print(f"{Path(path).name}: {len(pairs) - late - len(bad)} of {len(pairs)} pairs agree, "
              f"{len(bad)} differ, {late} not finished in {args.seconds:g} s")
        for (f, g, expected), r in bad:
            print(f"  {f} ; {g}: expected {expected}, result {r}")
        wrong += len(bad)
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
