#!/usr/bin/env python3
"""Derive the affine families for the one-block genus-two calculation.

Run with Python 3 and a C++17 compiler. The default compares the result
with notes/jones-genus-two-families.txt. Use --table to print the table.
All exponents use the inverse edge weights. See notes/jones-genus-two.md.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "notes/jones-genus-two-families.txt"
SHAPES = ("p01", "p013", "b01", "p012", "b03", "p0123", "b012")


def graph(shape):
    if shape[0] == "p":
        odd = [(i, (i+1) % 5) for i in range(5)]
        extra = [((i+2) % 5, (i+4) % 5) for i in range(5)]
    else:
        assert shape[0] == "b"
        odd = [(0, i) for i in range(1, 5)] + [(1, 2), (3, 4)]
        extra = [(1, 3), (1, 4), (2, 3), (2, 4)]
    edges = [tuple(sorted(e)) for e in odd + [extra[int(i)] for i in shape[1:]]]
    k = len(odd)
    sym = []
    for p in permutations(range(5)):
        image = [tuple(sorted((p[u], p[v]))) for u, v in edges]
        if set(image[:k]) == set(edges[:k]) and set(image[k:]) == set(edges[k:]):
            sym.append(tuple(edges.index(e) for e in image))
    return edges, k, sym


def partitions(word=(0,)):
    """Unordered partitions as words in order of first occurrence."""
    if len(word) == 5:
        yield word
    else:
        for i in range(max(word)+2):
            yield from partitions(word+(i,))


def times_y_plus(p, a):
    out = Counter()
    for h, c in p.items():
        out[h-1] += c
        out[h] += a*c
        out[h+1] += c
    return out


def equations(edges, k):
    # (E - (3-Y)) / M, with M the product of the original edge weights.
    parts = Counter(), Counter()

    def add(mask, h, c):
        parts[(h+sum(mask[:k])) % 2][mask+(h,)] += c

    for pi in partitions():
        if not max(pi):
            continue
        p = Counter({0: 1})
        for i in range(max(pi)-1):
            p = Counter({h: -c for h, c in times_y_plus(p, i).items()})
        mask = tuple(int(pi[u] == pi[v]) for u, v in edges)
        for h, c in p.items():
            add(mask, h, c)
    for h, c in [(-1, 1), (0, -3), (1, 1)]:
        add((1,)*len(edges), h, c)

    # Every bipartition crosses an even number of odd edges.
    # In the opposite parity to M every term has a factor Y.
    a, b = parts[1-k % 2], parts[k % 2]
    q = Counter()
    for h in range(3, -4, -1):
        for e, c in list(a.items()):
            if e[-1] == h and c:
                q[e[:-1]+(h-1,)] += c
                a[e] -= c
                a[e[:-1]+(h-2,)] -= c
    assert not any(a.values())
    return q, b


def run_solver(executable, shape):
    edges, k, sym = graph(shape)
    n = len(edges)
    lines = [f"{n} {k}"]
    for equation in equations(edges, k):
        for f, c in sorted(equation.items()):
            if c:
                lines.append(" ".join(map(str, (c, *f))))
        lines.append("0")
    # 0 on an odd edge means "neither +1 nor -1".
    patterns = {max(tuple(sign*pat[i] for i in p[:k]) for sign in (-1, 1) for p in sym)
                for pat in product((-1, 0, 1), repeat=k)}
    lines.append(str(len(patterns)))
    lines.extend(" ".join(map(str, pat)) for pat in sorted(patterns))
    out = subprocess.run([executable], input="\n".join(lines)+"\n", text=True,
                         check=True, stdout=subprocess.PIPE).stdout.splitlines()
    nodes, count = map(int, out[0].split())
    assert len(out) == count+1
    leaves = set()
    for line in out[1:]:
        *nums, d = map(int, line.split())
        assert len(nums) == n*(n+1) and d > 0
        leaves.add(tuple(tuple(Fraction(x, d) for x in nums[i:i+n+1])
                         for i in range(0, len(nums), n+1)))
    return nodes, leaves


def dimension(f):
    return sum(any(row[j] for row in f) for j in range(len(f)))


def contains(f, h):
    # Substituting h into the equations x = f(x) must give identities.
    for i, row in enumerate(f):
        for j, c in enumerate(h[i]):
            if c != ((row[-1] if j == len(f) else 0)
                     + sum(x*h[t][j] for t, x in enumerate(row[:-1]) if x)):
                return False
    return True


def cover(leaves, sym):
    out = []
    for f in sorted(leaves, key=lambda x: (-dimension(x), x)):
        neg = tuple(tuple(-x for x in r) for r in f)
        images = [tuple(y[i] for i in p) for p in sym for y in (f, neg)]
        if not any(contains(g, h) for g in out for h in images):
            assert contains(f, f)
            assert all(x.denominator == 1 for row in f for x in row)
            out.append(tuple(tuple(map(int, row)) for row in f))
    return out


def subset_coefficients(edges):
    """The binary state sum, independent of partitions and parity splitting.

    Omitted edges force equal endpoint colors. Do a subset difference
    transform to get the coefficients of products of original weights.
    """
    powers = [Counter({0: 1})]
    for _ in range(4):
        powers.append(Counter({h: -c for h, c in times_y_plus(powers[-1], -2).items()}))
    polys = []
    for mask in range(1 << len(edges)):
        v = list(range(5))
        for i, (a, b) in enumerate(edges):
            if not (mask >> i & 1):
                v = [v[a] if x == v[b] else x for x in v]
        polys.append(powers[len(set(v))-1].copy())
    for i in range(len(edges)):
        for mask, p in enumerate(polys):
            if mask >> i & 1:
                p.subtract(polys[mask ^ (1 << i)])
    polys[0].subtract(powers[2])
    return [(tuple(i for i in range(len(edges)) if mask >> i & 1), p)
            for mask, p in enumerate(polys) if any(p.values())]


def verify_family(f, k, coefficients):
    for i, r in enumerate(f):
        assert (r[-1]+sum(r[:k])) % 2 == int(i < k)
        assert any(r)
    p = Counter()
    for subset, coeff in coefficients:
        e = tuple(-sum(f[i][j] for i in subset) for j in range(len(f)+1))
        for h, c in coeff.items():
            p[e[:-1]+(e[-1]+h,)] += c
    assert not any(p.values())


def format_row(r):
    assert all(abs(x) <= 1 for x in r[:-1])
    terms = [("+" if x > 0 else "-")+chr(97+i) for i, x in enumerate(r[:-1]) if x]
    if r[-1] or not terms:
        terms.append(f"{r[-1]:+d}")
    return "".join(terms).lstrip("+")


def generate():
    lines = []
    with tempfile.TemporaryDirectory() as work:
        executable = Path(work) / "affine"
        subprocess.run(["c++", "-std=c++17", "-O2", HERE/"jones-genus-two-affine.cpp",
                        "-o", executable], check=True)
        for shape in SHAPES:
            edges, k, sym = graph(shape)
            nodes, leaves = run_solver(executable, shape)
            rows = cover(leaves, sym)
            print(shape, nodes, "nodes,", len(rows), "families", file=sys.stderr)
            coefficients = subset_coefficients(edges)
            for f in rows:
                verify_family(f, k, coefficients)
                lines.append(shape+" "+" ".join(map(format_row, f)))
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    assert __debug__ and sys.argv[1:] in ([], ["--table"])
    table = generate()
    if sys.argv[1:]:
        print(table, end="")
    else:
        assert table == TABLE.read_text()
        print("Affine cover and independent full state sums passed.")
