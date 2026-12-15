#!/usr/bin/env python3
"""Check the short-span table and the boundary examples of jones-pair-octahedron.md."""
from pathlib import Path
from runpy import run_path

obstructions = run_path(str(Path(__file__).with_name("jones-triangle-obstructions.py")))
cycles = obstructions["cycles"]
degree, flow = cycles["tree"]["degree"], cycles["flow"]


def check_table():
    rows = []
    for v in range(1, 9):
        for u in range(3):
            for h in range(1, v+1):
                P = degree["short_positive"](v, u, h)
                # Independent check of all eight interpolation constraints.
                exponents = range(h, h+8)
                assert [sum(a for a, i in zip(P, exponents) if i % 3 == k)
                        for k in range(3)] == [1, 0, 0]
                assert sum(a*1j**(i % 4) for a, i in zip(P, exponents)) == (-1)**v
                assert [sum(a*i**k for a, i in zip(P, exponents)) for k in range(1, 4)] == [
                    0, -6*v, -9*(8*v-4+4*u)]
                if P[0] == 1 and P[1] <= 0:
                    rows.append((v, u, h, -P[1], max(i for i, x in enumerate(P) if x)))
    assert rows == [(1, 0, 1, 0, 3), (2, 0, 1, 1, 5), (3, 0, 2, 0, 5),
                    (3, 1, 1, 1, 7), (4, 1, 1, 2, 7), (4, 1, 2, 1, 7),
                    (5, 1, 3, 0, 5), (5, 2, 1, 2, 7), (5, 2, 2, 1, 7),
                    (6, 2, 1, 3, 7)]
    assert degree["span_bound"](5, 3, 12, 1, 1) == 8
    assert degree["span_bound"](5, 3, 12, 3, 1) == 5


def chain(v, triangle):
    # A path with each vertex replaced by nonadjacent twins. For a terminal
    # triangle take just one last letter and make the penultimate twins adjacent.
    path = [0]+[z for i in range(1, v+1) for z in (i, i-1)]+[v]
    word = []
    for i in path:
        if triangle and i == v:
            word.append(2*i)
        elif 2*i in word and not (triangle and i == v-1):
            word.extend([2*i+1, 2*i])
        else:
            word.extend([2*i, 2*i+1])
    return word


def check_chain(v, triangle):
    word = chain(v, triangle)
    c = 2*v+2-int(triangle)
    signs = [1]*c
    ns, _, over = cycles["two"]["directed"](word, signs)
    info = cycles["two"]["analyze"](word, signs)
    assert info["v2"] == v and info["v3"] == 8*v-4
    omega, totals = flow["binary_data"](word, signs)
    r = len(flow["echelon"](omega)[0])//2
    assert r+2*v+2-c >= 3
    # This outside diagram alone has at most 10 labels.
    assert len(totals) <= 10
    top = max(flow["evaluate"](omega, totals))
    lower, loss = degree["positive_degree"](word, set(range(c)), ns, over, 0)
    assert lower <= top <= lower+loss

    # Place the first member of pair 0 between the first two visits and the rest.
    base = obstructions["octahedron"]()
    subword = [12+i for i in word]
    j = base.index(0)
    base[j:j+1] = subword[:2]+[0]+subword[2:]
    x = [9-v, 1, 1, 1, 0, 0]
    lengths = [10-2*u+2*int(i == 0) for i, u in enumerate(x)]
    w, s = cycles["sparse"]["expand"](base, [0]*6, lengths)
    assert len(s) == 58+4*v-int(triangle)
    data = cycles["analyze"](w, s)
    proof, = data["summands"]
    assert data["erased"] == 0 and proof["v2"] == proof["v3"] == 0
    assert proof["triangle_obstruction"]["graph"] == "octahedron"
    assert proof["component_variations"] == [4] and proof["length_cost"] == 2
    assert min(proof["degree_margins"]) == 2
    assert data["result"] == "Jones differs from one" and proof["degree_lower_bound"] == 24


if __name__ == "__main__":
    check_table()
    for v in (7, 8):
        for triangle in (False, True):
            check_chain(v, triangle)
    print("Verified the short-span table and four octahedra with 85 to 90 crossings.")
