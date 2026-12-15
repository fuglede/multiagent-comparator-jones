#!/usr/bin/env python3
"""Cyclic subgroup certificates for the last 44 genus-two families.

Words are tuples of signed generator numbers. Each power triple (w,z,t)
means z = w^t, for an arbitrary integer t. No powers are sampled.
See notes/jones-genus-two-cover.md for the presentation and proof.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import re
import runpy


affine = runpy.run_path(str(Path(__file__).with_name("jones-genus-two.py")))
graph, table = affine["graph"], affine["TABLE"]


@lru_cache(None)
def rotation(shape):
    """Check all cyclic orders on the five vertices, up to cyclic shifts."""
    edges = graph(shape)[0]

    def orders(i):
        neighbors = sorted(a+b-i for a, b in edges if i in (a, b))
        return [(neighbors[0],)+tail for tail in permutations(neighbors[1:])]

    planar = []
    for rot in product(*(orders(i) for i in range(5))):
        darts = {(i, j) for i, adj in enumerate(rot) for j in adj}
        faces = 0
        while darts:
            i, j = next(iter(darts))
            faces += 1
            while (i, j) in darts:
                darts.remove((i, j))
                i, j = j, rot[j][rot[j].index(i)-1]
        if 5-len(edges)+faces == 2:
            planar.append(rot)
    a, b = planar
    assert b == tuple(r[:1]+r[1:][::-1] for r in a)
    return a


def inverse(w):
    return tuple(-x for x in reversed(w))


def power(w, n):
    return w*n if n >= 0 else inverse(w)*(-n)


def reduce_word(w):
    out = []
    for x in w:
        if out and x == -out[-1]:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def cyclic(w):
    w = reduce_word(w)
    while w and w[0] == -w[-1]:
        w = w[1:-1]
    return w


def rotations(w):
    for i in range(len(w)):
        yield w[i:]+w[:i]


def variants(w):
    yield from rotations(w)
    yield from rotations(inverse(w))


def presentation(shape, entries):
    edges = graph(shape)[0]
    darts, powers = {}, []
    for (i, j), val in zip(edges, entries, strict=True):
        w = (-i, j) if i else (j,)  # x_0 = 1
        if re.fullmatch(r"-?\d+", val):
            edge = power(w, int(val))
        else:
            sign, t, offset = re.fullmatch(r"(-?)([a-i])([+-]\d+)?", val).groups()
            z = (5+len(powers),)
            powers.append((w, z, t))
            edge = power(w, int(offset or 0)) + power(z, -1 if sign else 1)
        darts[i, j], darts[j, i] = edge, inverse(edge)

    rel = [sum((darts[i, j] for j in adj), ()) for i, adj in enumerate(rotation(shape))]
    rel.extend(w+z+inverse(w)+inverse(z) for w, z, _ in powers)
    return set(range(1, 5+len(powers))), rel, powers


def substitute(w, i, replacement):
    return reduce_word(x for j in w for x in
                       (power(replacement, j//i) if abs(j) == i else (j,)))


def rules(rel):
    """If AB is a relator with A longer than B, replace A by B^-1."""
    out = {}
    for w in rel:
        k = len(w)//2+1
        for v in variants(w):
            out.setdefault(k, {})[v[:k]] = inverse(v[k:])
    return out


def shorten(w, rewrites, loop=False):
    while w:
        u = w+w if loop else w
        for k, replacements in rewrites.items():
            if k > len(w):
                continue
            for i in range(len(w) if loop else len(w)-k+1):
                if u[i:i+k] in replacements:
                    sub = replacements[u[i:i+k]]
                    if loop:
                        w = cyclic(sub+u[i+k:i+len(w)])
                    else:
                        w = reduce_word(w[:i]+sub+w[i+k:])
                    break
            else:
                continue
            break
        else:
            break
    return w


def simplify(gens, rel, powers):
    """Preserve necessary relations and a generating set. Never assume
    that a generator commuting with w must be a power of w.
    """
    for _ in range(100):
        rel = sorted({min(variants(v)) for w in rel if (v := cyclic(w))},
                     key=lambda w: (len(w), w))
        candidates = []
        for w in rel:
            for i, count in Counter(map(abs, w)).items():
                if count == 1:
                    k = w.index(i) if i in w else w.index(-i)
                    t = w[k+1:]+w[:k]
                    if w[k] > 0:
                        t = inverse(t)
                    candidates.append((len(w), sum(u.count(i)+u.count(-i) for u in rel), i, t))
        if candidates:
            _, _, i, t = min(candidates)
            assert i in gens and i not in map(abs, t)
            gens.remove(i)
            rel = [substitute(w, i, t) for w in rel]
            powers = [(substitute(w, i, t), substitute(z, i, t), name)
                      for w, z, name in powers]
            continue
        for j, w in enumerate(rel):
            t = shorten(w, rules(rel[:j]+rel[j+1:]), loop=True)
            if t != w:
                rel[j] = t
                break
        else:
            rw = rules(rel)
            powers = [(shorten(w, rw), shorten(z, rw), name) for w, z, name in powers]
            more = []
            for (w, z, t), (a, b, u) in combinations(powers, 2):
                if w == a and t == u:
                    v = shorten(cyclic(z+inverse(b)), rw, loop=True)
                    if v:
                        more.append(v)
            if not more:
                return gens, rel, powers
            rel.extend(more)
    raise AssertionError("simplification did not finish")


class Cosets:
    """Partial graph of H\\G, with H generated by a single seed word.

    Each vertex denotes a coset. Distinct vertices need not denote
    distinct cosets. Vertices are identified only by forced equalities.
    """

    def __init__(self, seed):
        self.edges = {}
        self.size = 1
        self.close(0, seed)

    def vertices(self):
        return sorted({0, *self.edges.values()})

    def path(self, i, w):
        for a in w:
            i = self.edges.get((i, a))
            if i is None:
                break
        return i

    def close(self, i, w):
        # We have proved that w is a loop at i. Draw a path, then
        # identify its end with i and fold equal outgoing labels.
        j = i
        for a in w:
            if (j, a) not in self.edges:
                k = self.size
                self.size += 1
                self.edges[j, a], self.edges[k, -a] = k, j
            j = self.edges[j, a]
        if j == i:
            return False
        merges = [(i, j)]
        while merges:
            a, b = sorted(merges.pop())
            if a == b:
                continue

            def project(x):
                return a if x == b else x

            merges = [(project(u), project(v)) for u, v in merges]
            new = {}
            for (u, x), v in self.edges.items():
                key = project(u), x
                if key in new:
                    merges.append((new[key], project(v)))
                new[key] = project(v)
            self.edges = new
        assert all(self.edges[v, -x] == u for (u, x), v in self.edges.items())
        return True

    def extend(self, rel, powers):
        for i in self.vertices():
            for w, z, _ in powers:
                if self.path(i, w) == i and self.close(i, z):
                    return True
            for w in rel:
                for v in rotations(w):
                    if self.path(i, v[:-1]) is not None and self.close(i, v):
                        return True
        return False

    def certify(self, gens, rel, powers):
        for _ in range(50):
            if all(self.path(0, (i,)) == 0 for i in gens):
                return True
            if not self.extend(rel, powers):
                break
        return False


def determinant(edges, entries):
    # Reduced weighted Laplacian determinant by the spanning tree formula.
    # Keys are sorted tuples of indeterminates. The result is a polynomial
    # identity in the parameters, including at the originally excluded zeros.
    out = Counter()
    for tree in combinations(range(len(edges)), 4):
        v = list(range(5))
        for j in tree:
            a, b = edges[j]
            v = [v[a] if x == v[b] else x for x in v]
        if len(set(v)) != 1:
            continue
        factors = []
        for j in tree:
            val = entries[j]
            if re.fullmatch(r"-?\d+", val):
                factors.append([((), int(val))])
            else:
                sign, t, offset = re.fullmatch(r"(-?)([a-i])([+-]\d+)?", val).groups()
                factors.append([((t,), -1 if sign else 1), ((), int(offset or 0))])
        for term in product(*factors):
            key, coeff = (), 1
            for vs, c in term:
                key += vs
                coeff *= c
            out[tuple(sorted(key))] += coeff
    assert abs(out[()]) == 1 and not any(v for k, v in out.items() if k)


def check():
    counts = Counter()
    for line in table.read_text().splitlines():
        shape, *entries = line.split()
        if shape in ("p01", "p013"):
            assert entries[:2] == ["1", "-1"]
        elif shape == "b01":
            assert any({"1", "-1"} <= {entries[i] for i in group}
                       for group in ((1, 4), (2, 3, 5)))
        else:
            assert shape in ("p012", "b03", "p0123", "b012")
            determinant(graph(shape)[0], entries)
            gens, rel, powers = simplify(*presentation(shape, entries))
            assert all(set(map(abs, w)) <= gens for w in
                       rel + [w for w, _, _ in powers] + [z for _, z, _ in powers])
            seeds = [()] + [(j,) for j in sorted(gens)] + [w for w, _, _ in powers]
            assert any(Cosets(seed).certify(gens, rel, powers) for seed in seeds), line
        counts[shape] += 1
    assert counts == {"p01": 4, "p013": 4, "b01": 17, "p012": 9,
                      "b03": 6, "p0123": 7, "b012": 22}
    print("25 diagram move checks and 44 cyclicity and determinant certificates passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
