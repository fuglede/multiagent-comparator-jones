#!/usr/bin/env python3
"""Check the many-triangle obstruction of notes/jones-many-triangles.md.

For input diagrams use jones-sparse-cycles.py, which handles erasures.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd
from pathlib import Path
from runpy import run_path

triangle = run_path(str(Path(__file__).with_name("jones-sparse-triangle.py")))
two_trees = run_path(str(Path(__file__).with_name("jones-two-trees.py")))
sparse, cycles = triangle["sparse"], triangle["cycles"]


def graph(edges, n):
    ns = [set() for _ in range(n)]
    for i, j in edges:
        ns[i].add(j)
        ns[j].add(i)
    return ns


def sides(path):
    return [tuple(sorted((i, j))) for i, j in zip(path, path[1:]+path[:1])]


def local(lengths, k):
    """Coefficients (2), allowing any number of copies of the triangle."""
    b = sum(lengths)-2*k
    assert (b >= max(1, k) or (b == -1 and not k)) and b % 2 == 1
    numerator = (-324-(6+3*b)**2-sum(max(1, abs(a))**2 for a in lengths)
                 +6*(k*k-k % 2))
    assert numerator % 4 == 0
    return 3*b-9, numerator//4


def coefficients(edges, sets, x, correction=0, subtract=None, seven=None):
    """Compute (c4, c5) after reduction to cliques at either cycle rank.

    At lower rank the marks include one -1 or 2 (see jones-triangle-tree.md).
    A missing edge in a triple or four-set can require a fifth-order
    correction. The shared-edge terms are in jones-partial-two-trees.md.
    An overlap can subtract one label on an edge, or make a diamond
    (see jones-overlapping-pairs.md).
    The seven-vertex component of jones-pair-twins.md is attached at seven.
    """
    ns = graph(edges, len(x))
    marks = [v-1 for v in x]
    triangles = [tuple(tri) for tri in cycles(ns, 3)]
    t = len(triangles)
    if seven is None:
        assert 0 < t and len(edges)-len(x) == sum(marks) in (t-1, t)
        assert sum(r*(r+1) for r in marks) == 2*t
    else:
        assert len(edges)-len(x) == t-1 and set(marks) <= {0, 1}
        assert sum(marks) == t-4 and not correction and subtract is None
    upper = sum(marks) == t
    multiplicity = Counter(e for tri in triangles for e in sides(tri))
    shared = [e for e, v in multiplicity.items() if v > 1]
    in_tri = set(multiplicity)
    labels = Counter()
    for s, m in Counter(sets).items():
        labels[tuple(sorted(s))] += m
    lengths = Counter()
    for s, m in labels.items():
        for pair in combinations(sorted(s), 2):
            lengths[pair] += m
    if subtract is not None:
        lengths[subtract] -= 1
    assert set(lengths) <= set(edges) and all(2 <= len(s) <= 3 for s in labels)
    assert all(v % 2 == 1 for v in lengths.values())
    B = Counter(i for tri in triangles for i in tri)
    d = [sum(marks[j] for j in js) for js in ns]
    # One value x=3 replaces three scalar factors at x=2.
    fourth, fifth = (-12, -102) if 3 in x else (0, 0)
    if seven is not None:
        r = marks[seven]
        fourth -= 36+24*r
        fifth += -294-216*r+48*(B[seven]-d[seven])
    z = e = 0
    long_edge_gain = 0
    effective = {}
    for tri in triangles:
        w = sum(marks[i] for i in tri)
        k = labels[tuple(sorted(tri))]
        a = [lengths[edge] for edge in sides(tri)]
        b = sum(a)-2*k
        effective[frozenset(tri)] = b
        u4, u5 = local(a, k)
        fourth += u4+12*w
        fifth += u5+12*w*w+(78+6*b)*w
        if upper:
            z += (0, 2, 3, 3)[w]
        fifth -= 48*w
    for i, j in edges:
        inside = (i, j) in in_tri
        if marks[i] and marks[j]:
            e += int(not inside)
            fourth -= 12*marks[i]*marks[j]
            fifth -= 12*marks[i]*marks[j]*(5+marks[i]+marks[j])
        a = lengths[i, j]
        if a:
            cost = 3*(a*a-1)//4
            fourth += cost
            fifth += (2-a+2*(marks[i]+marks[j]))*cost
            long_edge_gain += (4+a-2*(marks[i]+marks[j]))*cost
            returns = multiplicity[i, j]
            fifth -= returns*8*cost//3
            long_edge_gain += returns*8*cost//3
    fifth += 12*sum(B[i]+sum(marks[j]**2 for j in ns[i])-(B[i]-v)**2
                    for i, v in enumerate(d))
    for i, j in shared:
        for u, v in combinations(ns[i] & ns[j], 2):
            assert u not in ns[v]
            b1 = effective[frozenset((i, j, u))]
            b2 = effective[frozenset((i, j, v))]
            w = marks[i]+marks[j]+marks[u]+marks[v]
            fourth += 6
            # Undo two single-corner terms (-24 each), then add the
            # square, its diagonal and the triple corrections.
            fifth += 48-96-9*(b1+b2)+12*w
    higher = two_trees["five_vertex_terms"](ns, cycles(ns, 5))
    fourth_cycles = 0
    fifth_cycles = correction+higher
    for square in cycles(ns, 4):
        if square[2] in ns[square[0]] or square[3] in ns[square[1]]:
            continue
        fourth_cycles += 18
        fifth_cycles += 24+36*sum(marks[i] for i in square)
        fifth_cycles -= sum(3*lengths[edge] for edge in sides(square))
    fourth += fourth_cycles
    fifth += fifth_cycles
    if not upper:
        assert not correction and (3 in x or fifth < 6*fourth)
        return fourth, fifth
    p = sum(marks[i] for i in B)
    L = sum(min(B[i], d[i]) for i in B)
    duplicates = 3*t-len(in_tri)
    assert L <= min(3*t, z+2*t+duplicates-p+min(e, p))
    R = fifth_cycles-6*fourth_cycles-long_edge_gain
    diamonds = sum(v*(v-1)//2 for v in multiplicity.values())
    loss = (90 if p <= 1 else 42)*diamonds
    assert fifth-6*fourth <= -66*t-12*z+24*L-12*e-loss+R
    if diamonds:
        # A diamond with fewer than four marks gives a larger loss.
        assert fifth-6*fourth <= R-6*t-30*diamonds-48
    assert fifth < 6*fourth
    return fourth, fifth


def triangle_pieces(ns):
    """Components of edge-triangle incidence, including isolated edges."""
    unseen = {(u, v) for u, row in enumerate(ns) for v in row if u < v}
    while unseen:
        stack = [unseen.pop()]
        edges = []
        while stack:
            i, j = stack.pop()
            edges.append((i, j))
            for k in ns[i] & ns[j]:
                for v in (i, j):
                    e = (v, k) if v < k else (k, v)
                    if e in unseen:
                        unseen.remove(e)
                        stack.append(e)
        yield edges


def score(ns, square):
    holes = sum(c[2] not in ns[c[0]] and c[3] not in ns[c[1]] for c in cycles(ns, 4))
    return square*holes+two_trees["five_vertex_terms"](ns, cycles(ns, 5))


def triangle_edge_rank(ns):
    """Cycle rank after discarding all edges belonging to no triangle."""
    rows = [{j for j in row if not row.isdisjoint(ns[j])} for row in ns]
    components = sum(1 for _ in sparse["components"](range(len(ns)), rows))
    return sum(map(len, rows))//2 - len(ns) + components


def chord_period(ns, first):
    """Period of the sole cycle modulo triangles, from a spanning forest.

    Requires a K4-free circle graph where the edges in triangles have
    one cycle beyond their triangle span. See jones-chord-period.md.
    """
    potential = {}
    delta = 0
    for root in range(len(ns)):
        if root in potential:
            continue
        potential[root] = 0
        stack = [root]
        while stack:
            i = stack.pop()
            for j in ns[i]:
                z = next(iter(ns[i] & ns[j]), None)
                if z is None:
                    continue
                a, b = first[i], first[j]
                step = 1 + (min(a, b) < first[z] < max(a, b))
                value = potential[i] + (step if a < b else -step)
                if j in potential:
                    delta = gcd(delta, value-potential[j])
                else:
                    potential[j] = value
                    stack.append(j)
    return 6+delta


def excess_atom(ns):
    """Keep the one piece with rank t+1 across each clique separator.

    Requires independent triangles and rank t+1. The pieces inherit
    these edge and triangle counts additively after subtracting their
    common clique. No separator can have more than three vertices.
    """
    def retain(parts, sep):
        for part in parts:
            vertices = part | sep
            names = {v: i for i, v in enumerate(sorted(vertices))}
            rows = [{names[j] for j in ns[i] & vertices} for i in names]
            rank = sum(map(len, rows))//2-len(rows)+1
            if rank > sum(1 for _ in cycles(rows, 3)):
                return rows
        raise AssertionError("no piece with an extra cycle")

    def cliques():
        for i in range(len(ns)):
            yield {i}
        for i, row in enumerate(ns):
            for j in row:
                if i < j:
                    yield {i, j}
        for tri in cycles(ns, 3):
            yield set(tri)

    components = sparse["components"]
    ns = retain(components(range(len(ns)), ns), set())
    while True:
        vertices = set(range(len(ns)))
        for sep in cliques():
            parts = list(components(vertices-sep, ns))
            if len(parts) > 1:
                ns = retain(parts, sep)
                break
        else:
            return ns


def block_savings(ns, square):
    """Yield (s-1, L(u)-R) in blocks with at least two basis triangles."""
    for edges in triangle_pieces(ns):
        if len(edges) < 4:
            continue
        relabel = {v: i for i, v in enumerate(sorted(set().union(*edges)))}
        n = len(relabel)
        s = len(edges)-n+1
        u = s-n+2
        assert u >= 0
        block = graph([(relabel[i], relabel[j]) for i, j in edges], n)
        yield s-1, 13*(u//2)+30*(u % 2)-score(block, square)


def connected_neighborhoods(ns):
    """Every nonempty open neighborhood induces a connected subgraph."""
    components = sparse["components"]
    return all(sum(1 for _ in components(row, ns)) <= 1 for row in ns)


def triangle_remainder(ns):
    """Return (triangle count, triangles left after removing free edges).

    Only a triangle with an edge used once is removed. An edge reaches
    count one at most once. Its XOR then names the sole incident triangle.
    """
    triangles = list(cycles(ns, 3))
    counts = Counter()
    indices = Counter()
    for i, tri in enumerate(triangles):
        for edge in sides(tri):
            counts[edge] += 1
            indices[edge] ^= i
    stack = [edge for edge, count in counts.items() if count == 1]
    while stack:
        edge = stack.pop()
        if not counts[edge]:
            continue
        i = indices[edge]
        for side in sides(triangles[i]):
            counts[side] -= 1
            indices[side] ^= i
            if counts[side] == 1:
                stack.append(side)
        triangles[i] = None
    return len(triangles), [tri for tri in triangles if tri is not None]


def triangle_obstruction(ns, word, remainder):
    """Find a K4 or induced octahedron as in jones-triangle-obstructions.md."""
    ends = {v: [] for tri in remainder for v in tri}
    for i, v in enumerate(word):
        if v in ends:
            ends[v].append(i)
    length = len(word)
    _, x, start = min(((j-i) % length, v, j)
                      for v, (u, w) in ends.items() for i, j in [(u, w), (w, u)])
    # start is the first endpoint of x on the complementary (outside) arc.
    order = {v: min((p-start) % length for p in pos) for v, pos in ends.items()}
    marked = {v: set() for v in ends}
    for tri in remainder:
        if x in tri:
            u, v = (z for z in tri if z != x)
            marked[u].add(v)
            marked[v].add(u)
    a = min((v for v in ends if marked[v]), key=order.get)
    b, d = sorted(marked[a], key=order.get)[:2]
    if b in ns[d]:
        return [x, a, b, d]
    c = min(marked[b]-{a}, key=order.get)
    if a in ns[c]:
        return [x, a, b, c]
    y = next(z for tri in remainder if a in tri and d in tri and x not in tri
             for z in tri if z not in (a, d))
    if x in ns[y]:
        return [x, y, a, d]
    assert d in ns[c] and {a, b, c, d} <= ns[y]
    return [x, y, a, c, b, d]


def applies(ns, first=None, reduction=None, word=None):
    """Test a graph on pairs from a classical diagram with c2 = c3 = 0."""
    if two_trees["locally_forest"](ns):
        return True
    t, remainder = triangle_remainder(ns)
    if remainder:
        if reduction is not None and word is not None:
            witness = triangle_obstruction(ns, word, remainder)
            reduction["triangle_obstruction"] = {
                "graph": "K4" if len(witness) == 4 else "octahedron",
                "vertices": witness,
            }
        return False
    # Triangle independence suffices by notes/jones-independent-triangles.md.
    # Keep reporting the period when the edges in triangles have one
    # extra cycle. No separator search or five-set score is needed here.
    if first is not None and reduction is not None:
        rank = sum(map(len, ns))//2-len(ns)+sum(
            1 for _ in sparse["components"](range(len(ns)), ns))
        if rank == t+1 and triangle_edge_rank(ns) == rank:
            reduction["chord_period"] = chord_period(ns, first)
    return True


def prepare(word, signs, info, overlaps=None, reduction=None):
    """Absorb outside components. Collect the new pairs and exceptional cases."""
    edges = list(info["edges"])
    pairs = [(i-1, j-1) for i, j in info["pairs"]]
    G = graph(edges, len(pairs))
    names = {u: i for i, (u, _) in enumerate(pairs)}
    representatives = [names[x] for x in word if x in names]
    positions = {}
    for i, x in enumerate(representatives):
        positions.setdefault(x, i)
    if not applies(G, [positions[i] for i in range(len(G))], reduction, representatives):
        return None
    ns, _, _ = sparse["two"]["directed"](word, signs)
    J = {i for i, s in enumerate(signs) if s > 0}.difference(*pairs)
    blocks = list(sparse["components"](J, ns))
    x = [-d//2 for d in info["D"]]
    support = {j: tuple(i for i, (u, _) in enumerate(pairs) if u in ns[j]) for j in J}
    sets = []
    if any(len(b) > 4 for b in blocks):
        if reduction is None:
            return None
        blocks = shrink(blocks, ns, support, edges, x, reduction)
    for block in blocks:
        if len(block) == 1:
            s = support[next(iter(block))]
            if len(s) > 1:  # singleton labels already contribute to D
                sets.append(s)
            continue
        if any(len(support[j]) > 1 for j in block):
            if overlaps is None:
                return None
            assert not overlaps
            overlaps.append(overlap(block, ns, support, edges, sets, x))
            continue
        parents = set().union(*(support[j] for j in block))
        if len(parents) == 2:
            i, j = sorted(parents)
            p = len(x)
            assert len(block) == 4
            assert all((v in ns[u]) == (support[u] != support[v])
                       for u, v in combinations(block, 2))
            edges.extend([(i, p), (p, p+1), (j, p+1)])
            x.extend([2, 2])
            continue
        i, = parents
        attached = {j for j in block if support[j]}
        assert len(block) in (3, 4) and len(attached) in (2, 3)
        assert any((v in ns[u]) == (len(block) == 3) for u, v in combinations(attached, 2))
        edge = (i, len(x))
        edges.append(edge)
        x.append(2)
        if len(attached) == 3:
            sets.append(edge)
    if overlaps:
        i, j, p, subtract = overlaps[0]
        if subtract and (i, j) not in edges:
            # The other occurrence is an isolated outside crossing.
            sets.remove((i, j))
            overlaps[0] = (i, j, p, False)
    return edges, sets, x


def shrink(blocks, ns, support, edges, x, reduction):
    """Promote twins meeting at most one pair, using the original crossing names."""
    small = []
    reduction["twins"] = []
    while blocks:
        block = blocks.pop()
        if len(block) <= 4:
            small.append(block)
            continue
        # Equal open or closed neighborhoods detect both types of twins.
        pair = None
        for closed in (False, True):
            seen = {}
            for u in sorted(block):
                if len(support[u]) > 1:
                    continue
                key = frozenset(ns[u] | {u} if closed else ns[u])
                if key in seen:
                    pair = (seen[key], u)
                    break
                seen[key] = u
            if pair:
                break
        if pair is None:
            assert "seven" not in reduction
            reduction["seven"] = seven_attachment(block, ns, support)
            continue
        u, v = pair
        p = len(x)
        assert support[u] == support[v] and len(ns[u]) % 2 == 0
        x.append(len(ns[u])//2)
        edges.extend((j, p) for j in support[u])
        reduction["twins"].append([u+1, v+1])
        rest = block-{u, v}
        for j in rest & ns[u]:
            support[j] += (p,)
        blocks.extend(sparse["components"](rest, ns))
    return small


def seven_attachment(block, ns, support):
    """Check the exceptional graph and return its sole attachment."""
    assert len(block) == 7
    parent, = set().union(*(support[j] for j in block))
    linked = {j for j in block if support[j]}
    w, d = [j for j in block if len(ns[j] & block) == 2]
    y, = ns[w] & linked
    a, = ns[d] & linked
    z, = (ns[w] & block)-linked
    b, = (ns[d] & block)-linked
    c, = block-{w, d, y, z, a, b}
    assert linked == {w, d, y, a}
    assert ns[y] & block == ns[z] & block == {w, a, b, c}
    assert ns[a] & block == ns[b] & block == {d, y, z, c}
    return parent


def overlap(block, ns, support, edges, sets, x):
    """Replace the sole overlapping component by a vertex with x=3."""
    i, j = sorted({s for z in block if len(support[z]) > 1 for s in support[z]})
    common = [z for z in block if {i, j} <= set(support[z])]
    p = len(x)
    x.append(3)
    edges.extend([(i, p), (j, p)])
    if len(common) == 1:
        sets.extend([(i, p), (j, p)])
        return i, j, p, True
    if len(common) == 2 and len(block) == 4 and common[1] in ns[common[0]]:
        sets.append((i, p))
        return i, j, p, False
    # Two common twins, opposite in the square.
    u, v = next((u, v) for u, v in combinations(common, 2)
                if (v in ns[u]) == (len(block) == 3))
    rest = block-{u, v}
    extra = set().union(*(support[z] for z in rest))-{i, j}
    if extra:
        k, = extra
        assert len(rest) == 2 and all(support[z] == (k,) for z in rest)
        edges.extend([(p, p+1), (k, p+1)])
        x.append(2)
    else:
        sets.extend((*support[z], p) for z in rest if support[z])
    return i, j, p, False


def detect(word, signs, info):
    """Return the input unchanged for diagrams outside the upper-rank theorem."""
    t = info["triangles"]
    if t < 1 or info["cycle_rank"] != t+1 or len(info["edges"]) != len(info["pairs"])+t:
        return info
    data = prepare(word, signs, info)
    if data is None:
        return info
    assert not info["outside_nonedges"] and not info["length_cost"]
    fourth, fifth = coefficients(*data)
    return dict(info, result="Jones differs from one", order=4 if fourth else 5,
                coefficient=fourth or fifth, fourth=fourth, fifth=fifth,
                extra_leaves=len(data[2])-len(info["pairs"]))


def example(k=1):
    """2k triangles at a single vertex of a cycle of length 4k+2."""
    assert k >= 1
    r = 4*k+2
    n = r+4*k
    first = [0]
    chi = [0]*n
    b = [2+8*k]+[2]*(r-1)+[3]*(4*k)
    for i in range(2*k):
        u, v, z = r+2*i, r+2*i+1, n+i
        first = [u, v]+first+[z, u, v, z]
        if i < k:
            b[u] = 1
            j = 4*i+3
            chi[j] = b[j] = 1
    base = first+[r-1]+[x for i in range(1, r) for x in (i, i-1)]
    return sparse["expand"](base, chi, b)


def check_series():
    Taylor = triangle["Taylor"]
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C
    L = H*(1-X**-2)
    Z = H+B*X**2
    Z2 = H+B*X**4
    P, g = B*X**2/Z, X**2-1
    path = P*(1-P)*L*g**2/(1+P*g)**2
    assert path.c == [0]*4+[-12, -84]
    assert (L*path).c == [0]*5+[-24]
    for lengths in [(0, 0, 5), (1, 3, 5), (3, 3, 3), (3, 5, 7), (0, 0, 1, 5)]:
        A = sum(lengths)
        r = len(lengths)
        term = (q-2)*(q*C**2*X**-4)**(lengths.count(0)//2)
        for a in lengths:
            if a:
                term *= C*X**(-2-2*a)*(1-X**a)
        T = L**r+term
        marker = g/(1+P*g)*((1-2*P)*L**r+(1-P)*term)
        if r == 4:
            assert T.c == [0]*4+[18, 24-3*A]
            assert marker.c == [0]*5+[36]
            continue
        for k in range(min(lengths)+1):
            delta = (X**(-2*A)*(X**(4*k)-1)
                     +(q-2)*sum(X**(-A-a)*(X**(2*k)-1) for a in lengths)
                     +(q-2)*(q-4)*X**-A*(X**k-1))
            restore = P**3*Z**3*X**-12*delta/(q-1)**2
            assert (Z2/Z**2*(1+T)+restore).c == [1, 0, 0, 0, *local(lengths, k)]
            assert (marker+restore*g).c == [0]*4+[12, 90+6*(A-2*k)]
    for a in (3, 7):
        cost = 3*(a*a-1)//4
        gamma = Z*X**-4*(X**(-2*a)-X**-2+(q-2)*(X**-a-X**-1))/(q-1)
        assert (P**2*gamma).c == [0]*4+[cost, (2-a)*cost]
        assert (P*(1-P)*L**2*gamma).c == [0]*5+[-8*cost//3]


def self_test():
    check_series()
    flow = sparse["flow"]

    def compare(word, signs):
        info = detect(word, signs, sparse["analyze"](word, signs))
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        for d, coeff in enumerate([1, 0, 0, 0, info["fourth"], info["fifth"]]):
            assert sum(c*i**d for i, c in poly.items()) == factorial(d)*coeff
        return info["fourth"], info["fifth"]

    # Two triangles meet at a vertex and both share an edge with a square.
    base = [0, 3, 4, 1, 6, 0, 4, 6, 5, 2, 7, 1, 5, 7, 3, 2]
    assert compare(*sparse["expand"](base, [0]*6, [5, 5, 4, 2, 1, 3])) == (30, 48)
    # A triangle on a square, with three copies of a three-element set.
    # All four square edges have positive odd length.
    square = [(0, 1), (1, 2), (2, 3), (0, 3)]
    edges = square+[(0, 4), (1, 4)]
    sets = square[1:]+[(0, 1, 4)]*3
    result = coefficients(edges, sets, [2, 1, 1, 1, 1])
    # The binary form here has only the five alpha-beta edges.
    rows = [1 << ((i+5) % 10) for i in range(10)]
    totals = Counter(sum(1 << i for i in s) for s in sets)
    for i, bi in enumerate([6, 8, 4, 4, 5]):
        totals[1 << i] = -bi
        totals[1 << (i+5)] = 2
    poly = flow["evaluate"](rows, totals)
    for d, coeff in enumerate([1, 0, 0, 0, *result]):
        assert sum(c*i**d for i, c in poly.items()) == factorial(d)*coeff
    for k in (1, 2, 4):
        word, signs = example(k)
        info = detect(word, signs, sparse["analyze"](word, signs))
        assert (info["fourth"], info["fifth"]) == (0, -12*k*(k+8))
    print("Verified local series, two full binary sums and the examples with 2, 4 and 8 triangles.")


if __name__ == "__main__":
    self_test()
