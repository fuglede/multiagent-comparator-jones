#!/usr/bin/env python3
"""Find all Jones-one and all trivial proper cyclic lifts of one six-end tangle.

Number ends clockwise from top left (1,2,3 across top, 4,5,6 right to
left across bottom). Apply signed adjacent twists in the supplied order,
working outwards from a crossingless diagram. For instance
    python3 -S scripts/jones-periodic-three.py --start through 2 -1
    python3 -S scripts/jones-periodic-three.py --start 12 3 2 -3 -2
    python3 -S scripts/jones-periodic-three.py --face --start 12 4 3 4

'12' means the top arc begins at position 1 and the bottom arc begins
at position 2, both rows read left to right. See notes/jones-periodic-three.md.
"""

import argparse
import json
from math import factorial
from pathlib import Path
import runpy

here = Path(__file__).parent
tl = runpy.run_path(str(here / "jones-power-test.py"))
basis = list(tl["states"](6, 3))
names = ("11", "12", "21", "22", "through")
assert basis == [(1, 0, 3, 2, 5, 4), (1, 0, 5, 4, 3, 2), (3, 2, 1, 0, 5, 4),
                 (5, 2, 1, 4, 3, 0), (5, 4, 3, 2, 1, 0)]
caps = {i: [basis.index(tl["cap"](s, i-1)) for s in basis] for i in range(1, 6)}
one = {0: 1}
delta = {-1: -1, 1: -1}  # variable q = A^-2, t = q^2


def add(*terms):
    out = {}
    for term in terms:
        tl["add_shift"](out, term)
    return out


def shift(poly, k, sign=1):
    return {i+k: sign*c for i, c in poly.items()}


def times(f, g):
    return add(*(shift(f, i, c) for i, c in g.items()))


def sub(f, g):
    return add(f, shift(g, 0, -1))


def oriented(start, moves):
    # The final cyclic closure pairs positions i,5-i. Follow original
    # endpoint labels to orient a single component and count its winding.
    labels = list(range(6))
    crossings = []
    for move in moves:
        i = abs(move)-1
        x, y = labels[i:i+2]
        crossings.append((x, y, 1 if move > 0 else -1))
        labels[i:i+2] = [y, x]
    close = {x: y for x, y in zip(labels, labels[::-1])}
    direction = {}
    x = 0
    while x not in direction:
        y = basis[start][x]
        direction[x], direction[y] = 1, -1
        x = close[y]
    if len(direction) < 6:
        return None
    winding = abs(sum(direction[x] for x in labels[:3]))
    w = sum(direction[x]*direction[y]*s for x, y, s in crossings)
    return winding, w


def vector(start, moves):
    out = {start: one}
    for move in moves:
        out = tl["advance"](out, caps[abs(move)], 1 if move > 0 else -1)
    return [out.get(i, {}) for i in range(5)]


def blocks(start, moves, w):
    exponent = sum(1 if i > 0 else -1 for i in moves)
    x, y, z, h, a = [shift(poly, (3*w-exponent)//2, (-1)**(w % 2))
                      for poly in vector(start, moves)]
    left, right = add(a, times(x, delta), y), add(a, z, times(h, delta))
    b = add(left, right)
    c = sub(times(left, right), times(add(x, times(y, delta)), add(times(z, delta), h)))
    assert all(i % 2 == 0 for f in (a, b, c) for i in f)
    return tuple({i//2: v for i, v in f.items()} for f in (a, b, c))


def minus_one(poly):
    return sum(v*(-1)**(i % 2) for i, v in poly.items())


def meridians(start, moves):
    """Images of the six ordered boundary meridians in the tangle group."""
    images = [None]*6
    label = 0
    for i, j in enumerate(basis[start]):
        if i < j:
            label += 1
            images[i], images[j] = (label,), (-label,)
    return boundary_action(images, moves)


def boundary_action(initial, moves):
    """Apply the meridian changes on a punctured sphere, in execution order."""
    images = list(initial)
    multiply, inverse = tl["multiply"], tl["inverse"]
    for c in moves:
        i = abs(c)-1
        x, y = images[i:i+2]
        if c > 0:
            images[i], images[i+1] = y, multiply(inverse(y), x, y)
        else:
            images[i], images[i+1] = multiply(x, y, inverse(x)), x
    assert not multiply(*images)
    return images


def subgroup_rank(words):
    """Fold a bouquet of labeled loops, maintaining both edge orientations."""
    parent = [0]
    outgoing = [{}]

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def edge(v, letter, w):
        # A conflicting label forces identification of the two targets.
        pending = [(v, letter, w)]
        while pending:
            v, letter, w = pending.pop()
            v, w = find(v), find(w)
            existing = find(outgoing[v].setdefault(letter, w))
            if existing != w:
                parent[w] = existing
                pending.extend((existing, key, z) for key, z in outgoing[w].items())
                outgoing[w].clear()

    for word in words:
        v = 0
        for i, letter in enumerate(word):
            w = 0
            if i+1 < len(word):
                w = len(parent)
                parent.append(w)
                outgoing.append({})
            edge(v, letter, w)
            edge(w, -letter, v)
            v = w
    half_edges = sum(map(len, outgoing))
    vertices = sum(i == p for i, p in enumerate(parent))
    assert half_edges % 2 == 0
    return half_edges//2 - vertices + 1


def face_rank(start, moves):
    images = meridians(start, moves)
    rank = subgroup_rank(images[:3])
    assert rank == subgroup_rank(images[3:]) and rank in (2, 3)
    return rank


def from_12(start, moves):
    prepare = ((5, 4), (), (5, 4, 3, 2, 1), (2, 1), (2, 1, 3, 2))[start]
    return prepare+tuple(moves)


def twist_word(start, moves):
    """Apply one triple twist to this tangle, then undo its preparation from 12."""
    word = from_12(start, moves)
    return word+(1, 2)*3+tl["inverse"](word)


def bridge_word(start, moves, n=1):
    """Choose the complementary tangle with three through strings."""
    word = (4, 5)+from_12(start, moves)
    top = set(tl["permutation"](6, word)[:3])
    pairs = [(0, 1), (2, 3), (4, 5)]
    # Assign input pairs 12, 34, 56 to the paired, single and empty slots.
    # The single slot must receive end 4 on the top face.
    order = [{0: 4, 1: (3 if i in top else 2), 2: 0}[len({i, j} & top)]
             for i, j in pairs]
    h = tl["arrange"](1, pairs, order)+word
    labels = tl["permutation"](6, h)
    assert set(labels[:3]) == {0, 1, 3}
    assert face_rank(3, h) == 3   # S = 22
    z = (1, 2)*3
    return h+(z if n >= 0 else tl["inverse"](z))*abs(n)+tl["inverse"](h)


def face_test(start, moves):
    """Test the single straight coefficient even for a disconnected closure."""
    a = vector(start, moves)[4]
    if a:
        return {"through in q": a, "result": "nonzero through coefficient"}
    rank = face_rank(start, moves)
    out = {"through in q": {}, "face rank": rank}
    if rank == 2:
        return {**out, "result": "split tangle"}
    word = twist_word(start, moves)
    # Verify both the bracket and the nontriviality of the new example.
    assert vector(1, word) == [{}, {6: 1}, {}, {}, {}]
    assert face_rank(1, word) == 3
    assert lift_values(1, word)["proper periods"] == "all"
    bridge = bridge_word(start, moves)
    assert vector(0, bridge) == [{6: 1}, {}, {}, {}, {}]
    return {**out, "result": "nontrivial Jones-one knots",
            "periodic": {"start": "12", "word": word, "proper periods": "all"},
            "three bridges": {"start": "11", "word": bridge, "close against": "22"}}


def check_four_ends(start, moves):
    """Split off final moves on the separate triples if all others use ends 1..4."""
    split = max((i+1 for i, g in enumerate(moves) if abs(g) == 3), default=0)
    if any(abs(g) > 3 for g in moves[:split]):
        return None
    # A cap at 56 stays in place. Otherwise convert the initial matching
    # to the 22 input by a rotation on three adjacent ends.
    if start in (0, 2):
        return {"split": True}
    prefix = {1: (-1, -2), 3: (), 4: (3, 2)}[start]
    sequence = prefix+tuple(moves[:split])
    helper = runpy.run_path(str(here / "four-strand-outer-transfers.py"))
    inv = helper["inv"]
    g = "".join(("abc" if x > 0 else "ABC")[abs(x)-1] for x in reversed(sequence))
    h = inv(g.translate(str.maketrans("cC", "aA"))) + g
    k = h+"b"+inv(h)+"B"
    reduced = "".join(helper["free_kernel"](k))
    return {"split": not reduced, "k in u,v": reduced}


def periods(start, moves):
    result = lift_values(start, moves)
    if result["proper periods"]:
        test = check_four_ends(start, moves)
        if test is None:
            rank = face_rank(start, moves)
            test = {"split": rank == 2, "face rank": rank}
        result.update(test)
        result["unknot periods"] = result["proper periods"] if test["split"] else []
    else:
        result["unknot periods"] = []
    return result


def lift_values(start, moves):
    data = oriented(start, moves)
    if data is None:
        return {"proper periods": [], "reason": "disconnected base"}
    winding, w = data
    a, b, c = blocks(start, moves, w)
    out = {"winding": winding, "a": a, "b": b, "c": c, "proper periods": []}
    assert minus_one(c) == minus_one(a)**2
    if winding != 1:
        return out
    assert (sum(a.values()), sum(b.values()), sum(c.values())) == (0, 1, 0)
    if minus_one(a) or minus_one(b) != 1:
        return out
    if not a and not c and b == one:
        out["proper periods"] = "all"
        return out
    # The prime weight argument (notes/jones-periodic-three-weight.md) settles n >= 4.
    last, now, scalar = {0: 2}, b, a
    for n in (2, 3):
        last, now, scalar = now, sub(times(b, now), times(c, last)), times(a, scalar)
        if add(now, shift(scalar, 1), shift(scalar, -1)) == one:
            out["proper periods"].append(n)
    assert len(out["proper periods"]) <= 1
    return out


def check_side(word):
    # Check (3) on the five crossingless states before changing to
    # two-dimensional block coordinates. word is in braid product order.
    braids = runpy.run_path(str(here / "four-strand-outer-transfers.py"))
    m = braids["burau"](word, 2)
    l = sum(m[1][0].values())
    assert l >= 0
    y = {1: 1}
    p = add(m[1][0], times(sub(one, y), m[1][1]))
    target = add(times({0: 1, 1: -1, 2: 1}, {i: 1 for i in range(l)}),
                 times(sub(one, y), {1: 1, -1: 1}))
    if l == 0:
        assert max(p)-min(p) == 1
    else:
        assert max(p)-min(p) <= l
    expected = {2*i: v*(-1)**(i % 2) for i, v in sub(target, p).items()}
    moves = [{"a": 1, "b": 2, "A": -1, "B": -2}[x] for x in reversed(word)]
    _, _, _, h, a = vector(4, moves)
    twist = {2*i+1: (-1)**i for i in range(l)}
    through = add(times(add(twist, delta), a), h)
    observed = shift(times(sub(times(delta, delta), one), through), 1)
    assert observed == expected


def check_triples():
    def top_at_one(v, moves):
        return sum(c*sum(vector(j, moves)[4].values()) for j, c in enumerate(v))

    p = (2, 1, 1, 2, 3)
    representatives = ((), (3,), (3, 2, 4, 3), (3, 4, 5, 2, 3, 4, 1, 2, 3))
    assert [top_at_one(p, tl["inverse"](g)) for g in representatives] == [3, -1, 1, -3]

    def dot(f, t):
        return sum(i*c*t**(i % 2) for i, c in f.items())

    for data in ((((2, 3), 1), ((2, -3), 1)),
                 (((2, 3), 2), ((2, 4, 3), -1)),
                 (((2, 2, 3), -2), ((2, -3), -2))):
        moves = ()
        square = linear = 0
        for g, k in data:
            twist = (1, 2)*6
            moves += g+(twist if k > 0 else tl["inverse"](twist))*abs(k)+tl["inverse"](g)
            moved = vector(1, g)[4]
            e = sum(moved.values())*top_at_one(p, tl["inverse"](g))
            # At q=-i, all exponents of the through coefficient agree
            # modulo 2. Remove one phase to compute its squared modulus.
            h = sum(c*(-1)**((i//2) % 2) for i, c in moved.items())**2
            assert abs(e) <= 1 and (h-e) % 2 == 0
            square += k*h
            linear += k*e
        a, b, c = blocks(1, moves, oriented(1, moves)[1])
        assert dot(c, -1) == 12*square
        assert dot(a, 1) == -2*linear
        if data[0] == ((2, 3), 1):
            assert (dot(a, -1), dot(b, -1), dot(c, -1)) == (0, 24, 24)


def check_higher_orders():
    # Euler derivatives at q=i, with no floating-point evaluation.
    def jet(poly, degree):
        return tuple(sum(c*i**degree*(-1)**((i//2) % 2)
                         for i, c in poly.items() if i % 2 == r) for r in (0, 1))

    inv = tl["inverse"]
    z = (1, 2)*6
    g = (2, 3)+z+(-3, -2)
    dd = times(delta, delta)
    for r in range(1, 4):
        # Conjugators g and its mirror. The second exponent is twice the first.
        pair = (g, tuple(-x for x in g))
        word = ()
        square = 0
        for k, h in enumerate(pair, 1):
            p = vector(1, h)[4]
            assert all(jet(p, l) == (0, 0) for l in range(r))
            u, v = jet(p, r)
            assert u*u+v*v == (factorial(r)*12**r)**2
            square += k*12**(2*r)
            word += h+z*k+inv(h)
        x, y, v, w, a = vector(1, word)
        # Pair against m_12 and remove the common q^36.
        pairing = add(a, times(delta, add(x, w)), times(dd, y), v)
        change = sub(shift(pairing, -36), dd)
        assert all(jet(change, l) == (0, 0) for l in range(2*r+1))
        assert jet(change, 2*r+1) == (24*(-1)**r*factorial(2*r+1)*square, 0)
        g = g+z+inv(g)+inv(z)


def check_side_word():
    j = (1, 2)*3
    # Compare as products in the four-strand group, before acting on diagrams.
    assert tl["free_action"](4, (j+(3,))*2) == tl["free_action"](4, (1, 2, 3)*4+(1, 1))

    def coords(start, moves):
        _, _, _, h, a = vector(start, moves)
        return shift(h, 0, -1), add(times(a, delta), h)

    # Verify both projective generators directly in the Laurent variable q.
    # The common factor of K in these coordinates is q².
    d = {4: 1, 2: -1, 0: 1}
    for start in range(5):
        z, w = coords(start, ())
        assert coords(start, (3,)) == (z, shift(w, 2, -1))
        top = add(times(d, z), times({4: 1, 2: -1}, w))
        bottom = sub(times(sub({-2: 1}, d), z), times(d, w))
        assert coords(start, (3,)+j) == (shift(top, 2), shift(bottom, 2))


def check_blocks():
    helper = runpy.run_path(str(here / "four-strand-outer-transfers.py"))

    def column(word, size):
        # Convert the y=-q² Burau convention to the cap basis.
        return [{2*i+1-j: v*(-1)**(i % 2) for i, v in row[1].items()}
                for j, row in enumerate(helper["burau"](word, size))]

    assert vector(3, (-1, -2)) == [{}, {-1: 1}, {}, {}, {}]
    assert vector(3, (3, 2)) == [{}, {}, {}, {}, {1: 1}]
    for word in ("", "b", "c", "acBBac", "aBBcCaBC", "bCCabbA", "cbcbABaC"):
        moves = tuple({"a": 1, "b": 2, "c": 3, "A": -1, "B": -2, "C": -3}[x]
                      for x in reversed(word))
        u, v, w, z, a = vector(3, moves)
        assert [v, z, a] == column(word, 3)
        assert [add(times(delta, u), v, a), add(times(delta, w), z)] == column(word, 2)
        test = check_four_ends(3, moves)
        assert test["split"] == (not a and times(u, z) == times(v, w))
        for start in range(5):
            assert check_four_ends(start, moves)["split"] == (face_rank(start, moves) == 2)
    assert check_four_ends(3, (4, 3)) is None
    assert periods(3, (-1, -2))["unknot periods"] == "all"
    assert not check_four_ends(3, (3,))["split"]


def check_faces():
    # A generating triple with a redundant conjugate, and one with no redundancy.
    assert subgroup_rank([(1,), (2, -1, -2), (2,)]) == 2
    assert subgroup_rank([(1,), (2, -1, -2), (3,)]) == 3
    assert subgroup_rank([(1, 2), (-2, -1), (), (1, 2, 1, 2)]) == 1
    assert subgroup_rank([(), ()]) == 0
    for start in range(5):
        for moves in ((1, -2, 3, 4, -5, -3), (4, 3, 2, -1, 3, -5, 2, -3)):
            images = meridians(start, moves)
            assert subgroup_rank(images) == 3
            assert meridians(start, moves+tl["inverse"](moves)) == meridians(start, ())
            assert face_rank(start, moves) == face_rank(start, tuple(-x for x in moves))
    assert face_rank(4, (4, 3)) == 2
    assert face_rank(4, (5, 3)) == 3
    result = periods(1, (4, 3, 4, -3, -4, -3))
    assert result["face rank"] == 2 and result["unknot periods"] == "all"
    assert face_test(0, ())["result"] == "split tangle"  # disconnected closure
    assert face_test(4, ())["through in q"] == one
    for start in range(5):
        for moves in ((), (3, 2, 1, -4, 3), (4, 3, 4, -3, -4, -3)):
            word = twist_word(start, moves)
            before = vector(start, moves)
            after = vector(1, word)
            assert (after == [{}, {6: 1}, {}, {}, {}]) == (not before[4])
            unchanged = not any(tl["multiply"](*meridians(1, word)[i:i+2]) for i in (0, 3))
            assert unchanged == (face_rank(start, moves) == 2)
            if not before[4]:
                for n in (1, -2):
                    bridge = bridge_word(start, moves, n)
                    assert vector(0, bridge) == [{6*n: 1}, {}, {}, {}, {}]


def self_test():
    check_higher_orders()
    check_faces()
    check_blocks()
    check_side_word()
    check_triples()
    for word in ("", "aa", "B", "aBa", "BB", "BBaB", "aBaaBBaaBB",
                 "abababb", "ababababababBa"):
        check_side(word)
    assert periods(1, ())["proper periods"] == "all"
    assert periods(2, ())["proper periods"] == "all"
    assert periods(0, ())["proper periods"] == []
    assert periods(4, (1, 2))["winding"] == 3
    assert periods(4, (-2, -3, 1, 2))["proper periods"] == "all"
    for start, moves in ((1, (3, 2, -3, -2)), (4, (1, -2, 3, 4, 5, 1)),
                         (2, (2, 3, 2, -4, 5, 3)), (4, (2, 3, 3, 3, -4, -1, 5))):
        original = periods(start, moves)
        mirror = periods(start, [-x for x in moves])
        assert original["proper periods"] == mirror["proper periods"]
        if "a" in original:
            for field in ("a", "b", "c"):
                assert original[field] == {-i: x for i, x in mirror[field].items()}
    print("Face ranks, four ends, triple twists, side attachments, winding, determinant and mirrors passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--face", action="store_true",
                        help="test the through coefficient and construct a twist if it vanishes")
    parser.add_argument("--start", choices=names, default="through")
    parser.add_argument("twists", type=int, nargs="*")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if any(abs(x) not in caps for x in args.twists):
        parser.error("use signed indices 1 through 5")
    test = face_test if args.face else periods
    print(json.dumps(test(names.index(args.start), args.twists), indent=2))


if __name__ == "__main__":
    main()
