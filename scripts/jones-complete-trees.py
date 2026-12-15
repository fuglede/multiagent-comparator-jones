#!/usr/bin/env python3
"""Complete graphs with attached trees, as in notes/jones-complete-trees.md."""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

complete = run_path(str(Path(__file__).with_name("jones-complete-pairs.py")))


def split_graph(n, edges):
    """Prune leaves. Require one complete graph on at least three vertices."""
    ns = [set() for _ in range(n)]
    for i, j in edges:
        ns[i].add(j)
        ns[j].add(i)
    queue = [i for i in range(n) if len(ns[i]) == 1]
    parent = {}
    while queue:
        j = queue.pop()
        if not ns[j]:
            return None
        i = ns[j].pop()
        parent[j] = i
        ns[i].remove(j)
        if len(ns[i]) == 1:
            queue.append(i)
    roots = set(range(n))-parent.keys()
    if len(roots) < 3 or any(len(ns[i]) != len(roots)-1 for i in roots):
        return None
    return roots, parent


def coefficients(x, neighbors, roots, parent):
    """Evaluate (4) after checking the support and length hypotheses."""
    n = len(roots)
    t = comb(n, 3)
    r = [a-1 for a in x]
    lengths = {}
    for j, i in parent.items():
        a = len(neighbors[i] & neighbors[j])
        if r[j] < 0 or a > max(1, 2*r[j]):
            return None
        assert not a or a % 2 == 1
        lengths[j] = a
    for i, j in combinations(range(len(x)), 2):
        if i in roots and j in roots:
            continue
        if parent.get(i) != j and parent.get(j) != i and neighbors[i] & neighbors[j]:
            return None
    v = sum(r[j] for j in parent)
    w = sum(r[j]**2 for j in parent)
    assert sum(x[i] for i in roots) == comb(n, 2)-v
    assert sum(z*(z-1) for z in x) == 2*t
    roots = sorted(roots)
    fourth, fifth = complete["core_terms"]([x[i] for i in roots], [neighbors[i] for i in roots])
    assert 10*fifth < 81*t*v
    core_fifth = fifth
    fourth -= 6*v*v
    fifth -= 12*t*v+30*v*v+12*v*w
    forest = [[] for _ in x]
    for j, i in parent.items():
        forest[i].append(j)
        forest[j].append(i)
        R, s, a = r[i], r[j], lengths[j]
        Q = 3*(a*a-1)//4 if a else 0
        fourth += Q-12*R*s-2*s*(s+3)**2
        fifth += (-s*(s**3+15*s*s+45*s+49)
                  -12*R*s*(5+R+s)+(2-a+2*R+2*s)*Q)
        if i not in parent:
            fifth += 24*s*(x[i]+v)
    for row in forest:
        fifth -= 12*(sum(r[i] for i in row)**2-sum(r[i]**2 for i in row))
    assert 5*fifth <= 5*core_fifth-42*t*v-30*v*v-60*v*w < 0
    return fourth, fifth


def detect(pairs, ns, outside, info, components):
    """Try to promote twins starting at the known pairs, one branch at a time."""
    split = split_graph(len(pairs), info["edges"])
    if split is None:
        return {}
    roots, parent = split
    pairs = list(pairs)
    x = [-d//2 for d in info["D"]]
    pending = list(components(outside, ns))
    isolates = set()
    promoted = []
    while pending:
        block = pending.pop()
        if len(block) == 1:
            isolates.update(block)
            continue
        attachment = [(i, ns[u] & block) for i, (u, _) in enumerate(pairs) if ns[u] & block]
        if len(attachment) != 1:
            return {}
        i, incident = attachment[0]
        # Among the neighbors of the parent prefer the highest degree twins.
        u = max(incident, key=lambda a: (len(ns[a]), -a))
        z = next((a for a in sorted(incident-{u}) if ns[u]-{a} == ns[a]-{u}), None)
        if z is None:
            return {}
        parent[len(pairs)] = i
        pairs.append((u, z))
        promoted.append([u+1, z+1])
        x.append(len(ns[u])//2)
        pending.extend(components(block-{u, z}, ns))
    neighbors = [ns[u] & isolates for u, _ in pairs]
    if parent:
        values = coefficients(x, neighbors, roots, parent)
        if values is None:
            return {}
    else:
        values = complete["coefficients"](x, neighbors)
    fourth, fifth = values
    return dict(result="Jones differs from one", fourth=fourth, fifth=fifth,
                order=4 if fourth else 5, coefficient=fourth or fifth,
                clique_size=len(roots), promoted_pairs=promoted)


def check_log(Taylor):
    """Check (5) as a polynomial identity by finite differences in the moments."""
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    h = Taylor([Fraction(i == 1) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C

    def log(z):
        assert z.c[0] == 1
        return sum(Fraction((-1)**(j+1), j)*(z-1)**j for j in range(1, 6))

    def exp(z):
        assert z.c[0] == 0
        return 1+sum(Fraction(1, factorial(j))*z**j for j in range(1, 6))

    # Power coefficients in z of the logarithms in the table.
    columns = [
        [[3], [-3, 3], [6, -9, 3], [Fraction(-47, 4), Fraction(93, 4), Fraction(-27, 2), 2],
         [Fraction(49, 2), Fraction(-243, 4), Fraction(201, 4), -15, 1]],
        [[1], [1, -1], [0, 1, -1], [Fraction(-5, 12), Fraction(7, 12), Fraction(1, 2), Fraction(-2, 3)],
         [0, Fraction(-11, 12), Fraction(19, 12), Fraction(-1, 3), Fraction(-1, 3)]]]
    for weight, column in zip([B, -C], columns):
        for z in range(5):
            assert log(H+weight*X**(2*z-1)).c[1:] == [
                sum(a*z**j for j, a in enumerate(row)) for row in column]
    f = X**2/(X-1)
    powers = [h**k for k in range(1, 6)]
    for n in range(6):
        for a, b, c, d in [(0, 0, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0),
                           (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]:
            # Sums of x^j, then of (x-n+1)^j.
            raw = [sum(i**j for i in range(n))+v for j, v in enumerate([0, a, b, c, d])]
            sums = [sum(comb(j, k)*(1-n)**(j-k)*raw[k] for k in range(j+1)) for j in range(5)]
            left, right = [sum(p*sum(w*s for w, s in zip(row, sums))
                               for p, row in zip(powers, col)) for col in columns]
            value = log(f*exp(left)+(1-f)*exp(right))
            fourth = 6*comb(n+1, 4)-2*c
            fifth = -18*comb(n, 3)-42*comb(n, 4)-24*comb(n, 5)+c-d
            assert value.c[2:] == [-3*a, -3*(a+b),
                                  fourth-Fraction(9*a+6*b, 4)-6*a*a,
                                  fifth+12*comb(n, 3)*a-Fraction(5*a+21*b, 4)-6*a*a-12*a*b]


def tree_sum(Taylor, n, x, parents, lengths):
    """Expand the exact two-entry recursion with a single full root support."""
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C
    L = H*(1-X**-2)
    u = [Taylor(1) for _ in x]
    v = [Taylor(1) for _ in x]
    for j in range(len(x)-1, n-1, -1):
        i, a = parents[j-n], lengths[j-n]
        eps = C*X**(-2-a)*(X**a+X**-a-X-X**-1) if a else 0
        z = X**(2*(x[j]-1))*v[j]
        zero = H*u[j]+B*z
        u[i] *= zero
        v[i] *= zero+L*(z-u[j])+eps*z
    f = X**2/(X-1)
    left = prod(u[i]*H+v[i]*B*X**(2*x[i]-2*n+1) for i in range(n))
    right = prod(u[i]*H-v[i]*C*X**(2*x[i]-2*n+1) for i in range(n))
    return (f*left+(1-f)*right).c


def example(sparse, n, x, parents, lengths, chi, original):
    """Insert a child and its edge labels at one occurrence of the parent."""
    m = len(x)
    word = [m]+list(range(n))+[m]+list(range(n))
    label = m+1
    b = [2*n-1-2*u for u in x[:n]]+[0]*len(parents)
    for j, i in enumerate(parents, n):
        a = lengths[j-n]
        extra = list(range(label, label+a))
        label += a
        start = word.index(i)
        word[start:start+1] = [j]+extra+[i, j]+extra[::-1]
        b[i] += 2+a
        b[j] = 2+a+chi[j-n]-2*x[j]
    # The additional pairs have no negatives. Supply any remaining
    # positive neighbors as singleton supports.
    for j in range(n, m):
        if j in original:
            assert b[j] > 0
            continue
        assert b[j] <= 0
        extra = list(range(label, label-b[j]))
        label -= b[j]
        start = word.index(j)
        word[start:start+1] = extra+[j]+extra[::-1]
        b[j] = 0
    return sparse["expand"](word, [0]*n+chi, b)


def check_diagrams(cycles):
    sparse, flow = cycles["sparse"], cycles["flow"]
    check_log(cycles["triangle"]["Taylor"])

    def compare(word, signs, full):
        data = cycles["analyze"](word, signs)
        proof, = data["summands"]
        assert not data["erased"] and proof["v2"] == proof["v3"] == 0
        assert data["result"] == "Jones differs from one" and proof["fifth"] < 0
        if full:
            poly = flow["evaluate"](*flow["binary_data"](word, signs))
            for k, key in [(4, "fourth"), (5, "fifth")]:
                assert sum(i**k*c for i, c in poly.items()) == factorial(k)*proof[key]
        return proof

    base = [4, 5, 6, 0, 1, 6, 5, 2, 7, 8, 3, 9, 10, 8, 7, 10, 9, 4, 0, 1, 2, 3]
    word, signs = sparse["expand"](base, [0]*4, [9, 7, 5, 3])
    proof = compare(word, signs, True)
    assert len(signs) == 39 and proof["fourth"] == 0 and proof["coefficient"] == -576

    # Both chain endings, a long edge, branching at a root and a mix of
    # true and additional pairs. The last case has a negative root value.
    cases = [
        (4, [0, 1, 2, 0, 2, 2, 2], [0, 4, 5], [0]*3, [0]*3, []),
        (4, [0, 1, 2, 0, 2, 2, 2], [0, 4, 5], [0]*3, [0, 0, 1], []),
        (4, [0, 1, 2, 1, 3], [0], [3], [1], []),
        (4, [0, 1, 2, 0, 2, 2, 2], [0, 0, 3], [0, 1, 1], [0, 1, 0], []),
        (5, [0, 1, 2, 0, 4, 2, 2, 2], [0, 5, 6], [1]*3, [0]*3, [5, 6]),
        (8, list(range(7))+[-4]+[2]*11, [7]+list(range(8, 18)), [0]*11, [0]*11, []),
    ]
    for n, x, parents, lengths, chi, original in cases:
        w, s = example(sparse, n, x, parents, lengths, chi, original)
        proof = compare(w, s, len(flow["binary_data"](w, s)[1]) <= 14)
        assert proof["clique_size"] == n
        assert len(proof["promoted_pairs"]) == len(parents)-len(original)
        series = tree_sum(cycles["triangle"]["Taylor"], n, x, parents, lengths)
        assert series == [1, 0, 0, 0, proof["fourth"], proof["fifth"]]
    # A cycle attached at a vertex and two disjoint cliques cannot use (4).
    K = list(combinations(range(4), 2))
    assert split_graph(7, K+[(0, 4), (4, 5), (5, 6), (0, 6)]) is None
    assert split_graph(7, K+[(4, 5), (4, 6), (5, 6)]) is None


if __name__ == "__main__":
    check_diagrams(run_path(str(Path(__file__).with_name("jones-sparse-cycles.py"))))
    print("Verified the 39-crossing example and six trees against exact color sums.")
