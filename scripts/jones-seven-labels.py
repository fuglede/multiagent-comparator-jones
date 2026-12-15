#!/usr/bin/env python3
"""Check the Laurent coefficient argument in notes/jones-seven-labels.md.

Only signs, parities and bounds forced by coefficients are used.
There is no maximum permitted twist length.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy


EDGES = ((0, 1), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
HERE = Path(__file__).resolve().parent
boundary = runpy.run_path(str(HERE/"jones-octahedron.py"))["circles"]
echelon = runpy.run_path(str(HERE/"jones-seifert-flow.py"))["echelon"]
FULL = 127
B = [boundary(EDGES, z) for z in range(FULL+1)]


def symmetries():
    """Swap ends of 01, swap 2 and 3, or exchange the two parallel edges."""
    for choice in range(8):
        p = list(range(4))
        if choice & 1:
            p[:2] = [1, 0]
        if choice & 2:
            p[2:] = [3, 2]
        yield [choice >> 2, 1-(choice >> 2)] + [
            EDGES.index(tuple(sorted((p[u], p[v])))) for u, v in EDGES[2:]]


def exponent(s, t):
    twice = t.bit_count()-2+B[s ^ t]
    assert 0 <= twice <= 12 and twice % 2 == 0
    return twice//2


def patterns():
    for s in range(FULL+1):
        if B[s] != 2:
            continue
        if any(sum(((s >> i) & 1) << p[i] for i in range(7)) < s for p in symmetries()):
            continue
        links = [i for i in range(7) if B[s ^ (1 << i)] == 1]
        if len(links) < 3:
            continue
        # Six cycles, each a loop or an edge paired with the first link.
        basis = [(1 << j) ^ ((1 << links[0]) if j in links else 0)
                 for j in range(7) if j != links[0]]
        for odd in (0, 1):
            parity = tuple(int(odd and j in links) for j in range(7))
            J = [0]*6
            for i, j in combinations(range(6), 2):
                t, u = basis[i], basis[j]
                omega = 2-exponent(s, t | u)
                assert omega in (0, 1)
                entry = omega ^ (odd * ((t & u).bit_count() % 2))
                J[i] |= entry << j
                J[j] |= entry << i
            if len(echelon(J)[0]) == 6:
                yield s, parity


def check_ports(cases):
    """Reconstruct smoothing circles and knot orientations directly
    in the medial projection, independently of the two-form test.
    """
    # Cyclic edge orders. The two parallel copies have opposite orders.
    rot = ((0, 1, 2, 3), (1, 0, 5, 4), (2, 4, 6), (3, 6, 5))
    exterior = {}
    for v, order in enumerate(rot):
        for j, i in enumerate(order):
            for side in (-1, 1):
                exterior[i, v, side] = order[(j+side) % len(order)], v, -side
    assert all(exterior[q] == p for p, q in exterior.items())

    def smooth(p, selected):
        i, v, side = p
        return i, sum(EDGES[i])-v if selected else v, -side

    def oriented_knot(s, parity):
        p = next(iter(exterior))
        incoming = set()
        while p not in incoming:
            incoming.add(p)
            i, v, side = p
            if parity[i]:
                p = exterior[i, sum(EDGES[i])-v, side]
            else:
                p = exterior[smooth(p, 1-((s >> i) & 1))]
        return len(incoming) == 14 and all(
            smooth(p, (s >> p[0]) & 1) not in incoming for p in incoming)

    for s in range(FULL+1):
        left = set(exterior)
        count = 0
        while left:
            count += 1
            p = next(iter(left))
            while p in left:
                left.remove(p)
                q = smooth(p, (s >> p[0]) & 1)
                left.remove(q)
                p = exterior[q]
        assert count == B[s]
        if count != 2:
            continue
        links = [i for i in range(7) if B[s ^ (1 << i)] == 1]
        if len(links) < 3:
            continue
        for odd in (0, 1):
            parity = tuple(int(odd and i in links) for i in range(7))
            images = [(sum(((s >> i) & 1) << p[i] for i in range(7)),
                       tuple(parity[p.index(i)] for i in range(7))) for p in symmetries()]
            assert oriented_knot(s, parity) == (min(images) in cases)


def clean(p):
    return {z: {h: c for h, c in a.items() if c}
            for z, a in p.items() if any(a.values())}


def residual(s):
    """Expand D^3(V-1)/(D-1) by subsets of the seven independent weights."""
    q = [Counter()]
    for _ in range(6):
        out = Counter({0: 1})
        for i, c in q[-1].items():
            out[i] += 2*c
            out[i+1] -= c
            out[i-1] -= c
        q.append(out)
    p = {z: q[exponent(s, z)].copy() for z in range(FULL+1)}
    for j in range(7):
        for z in range(FULL+1):
            if (z >> j) & 1:
                p[z].subtract(p[z ^ (1 << j)])
    p[0].subtract(q[3])
    return clean(p)


def specialize(p, j, length):
    """Here length is the magnitude, after shifting all negative variables."""
    bit = 1 << j
    out = {}
    for z, a in p.items():
        b = out.setdefault(z & ~bit, Counter())
        for h, c in a.items():
            b[h+(length if z & bit else 0)] += c
    return clean(out)


def conclusion(s, fixed):
    """Each return value is one of the diagram arguments in the note."""
    for i, j in combinations(sorted(fixed), 2):
        if fixed[i]*fixed[j] != -1 or (s >> i ^ s >> j) & 1:
            continue
        if (i, j) == (0, 1):
            return "bigon"
        if i >= 2 and set(EDGES[i]) & set(EDGES[j]):
            return "slide"
    for sign in (-1, 1):
        m = [sign*fixed.get(i, 0) for i in range(7)]
        if s == 24 and (m[0], m[1], m[2], m[5], m[6]) == (1, 1, -1, -1, 3):
            if -2 in (m[3], m[4]):
                return "exception"
        if s == 89 and (m[0], m[1], m[3], m[4], m[6]) == (1, 2, -1, -1, 3):
            if -2 in (m[2], m[5]):
                return "exception"
    return None


def check(s, parity):
    counts = Counter()

    def prove(p, free, lower, negative, fixed):
        result = conclusion(s, fixed)
        if result:
            counts[result] += 1
            return
        assert p, (s, parity, fixed)
        if not free:
            counts["excluded"] += 1
            return

        # The lowest coefficient on the empty subset and highest on the
        # full subset each require an opposite contribution at that power.
        lists = []
        for end in (0, free):
            if end not in p:
                continue
            h = max(p[end]) if end else min(p[end])
            choices = []
            for z, a in p.items():
                if z == end:
                    continue
                changed = z ^ end
                least = sum(lower[i] for i in range(7) if changed >> i & 1)
                for k, c in a.items():
                    excess = (k-h if end else h-k)-least
                    if excess >= 0 and excess % 2 == 0 and c*p[end][h] < 0:
                        choices.append(changed)
            if not choices:
                counts["excluded"] += 1
                return
            lists.append(choices)
        assert lists, (s, parity, fixed)
        # Split one coordinate into its least value and the entire tail.
        options = min(lists, key=len)
        j = max(range(7), key=lambda i: sum((z >> i) & 1 for z in options))
        bit, u = 1 << j, lower[j]
        assert free & bit
        prove(specialize(p, j, u), free ^ bit, lower, negative,
              {**fixed, j: -u if negative & bit else u})
        prove(p, free, lower[:j]+[u+2]+lower[j+1:], negative, fixed)

    initial = residual(s)
    lower = [1 if odd else 2 for odd in parity]
    for negative in range(64):  # edge 6 positive up to mirroring
        prove({z ^ negative: a for z, a in initial.items()}, FULL, lower, negative, {})
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    cases = list(patterns())
    assert len(cases) == 9
    check_ports(cases)
    for s, parity in cases:
        counts = check(s, parity)
        print(s, "".join(str(i) for i, x in enumerate(parity) if x) or "-",
              *(counts[key] for key in ("excluded", "bigon", "slide", "exception")))
    # Neither exceptional shape can be discarded by more Jones tests.
    for s, entries in [(24, (1, 1, -1, -2, None, -1, 3)),
                       (89, (1, 2, -2, -1, -1, None, 3))]:
        p = residual(s)
        for i, m in enumerate(entries):
            if m is not None:
                p = specialize(p, i, m)
        assert not p
    print("Every branch excluded or reduced to a stated diagram move.")
