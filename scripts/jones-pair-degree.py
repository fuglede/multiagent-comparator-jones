#!/usr/bin/env python3
"""Degree test and the K4 exceptions in notes/jones-pair-degree.md."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

sparse = run_path(str(Path(__file__).with_name("jones-sparse-negative.py")))
trees = run_path(str(Path(__file__).with_name("jones-complete-trees.py")))
bouquets = run_path(str(Path(__file__).with_name("jones-clique-bouquets.py")))
flow = sparse["flow"]


def short_positive(v, u, h):
    """Coefficients of t^(-h) V modulo (1-t)^4 (1+t+t^2) (1+t^2)."""
    d = 2*(1-v-u)
    a, b = d//2, (v+d)//2
    # R0 = -v + d(t-1) + (t-1)^2 (a+bt).
    R = [-v-d+a, d-2*a+b, a-2*b, b]
    P = [1]+[0]*7
    for j, weight in [(0, 1), (1, -1), (3, -1), (4, 1)]:
        for i, x in enumerate(R):
            P[i+j] += weight*x
    tail = [-3, 4, -5, 6, -5, 4, -3, 1]
    for _ in range(h):
        P = [x-P[0]*y for x, y in zip(P[1:]+[0], tail)]
    return P


def span_bound(v, h, c, r, gap):
    """Use the positive comparison and notes/jones-pair-octahedron.md."""
    if gap is None or gap > 2 or v > 8:
        return 3 if v == 1 else 4
    assert 0 <= gap and 1 <= h <= v
    width = 8
    for u in range(gap+1):
        P = short_positive(v, u, h)
        if P[0] != 1 or P[1] > 0:
            continue
        if P[1] == 0 and c == 4*h and r != h:
            continue
        width = min(width, max(i for i, x in enumerate(P) if x))
    return width


def positive_degree(word, block, ns, over, gap=None):
    """Lower bound for the degree and upper bound for the loss in (1)."""
    names = {u: i for i, u in enumerate(sorted(block))}
    c = len(block)
    subword = [names[u] for u in word if u in block]
    omega, _ = flow["binary_data"](subword, [1]*c)
    h = len(omega)//2
    r = len(flow["echelon"](omega)[0])//2
    # Use the induced directions for the positive diagram after smoothing.
    mixed = sum(i < j and over[i] != over[j] for i in block for j in block & ns[i])
    assert mixed % 2 == 0 and 1 <= mixed//2 and c <= mixed+2
    width = span_bound(mixed//2, h, c, r, gap)
    loss = 0 if r == 0 else c-r-width
    assert loss >= 0
    return c+h-r-loss, loss


def chord_sum(word, tied):
    """Independence polynomial at -1 on the induced circle graph."""
    ends = [i for i in word if i in tied]
    first = {}
    # F[l,r] counts noncrossing selections using only chords wholly in [l,r).
    # If we use the chord ending at r-1, all others lie to its left or inside.
    size = len(ends)
    F = [[1]*(size+1) for _ in range(size+1)]
    for right, i in enumerate(ends):
        left = first.setdefault(i, right)
        for start in range(right+1):
            F[start][right+1] = F[start][right]
            if start <= left < right:
                F[start][right+1] -= F[start][left]*F[left+1][right]
    return F[0][size]


def four_clique(x, neighbors, attachments):
    """Equation (7), with the possible extra leaf already evaluated."""
    assert sorted(x) == ([0, 1, 1, 3] if attachments else [0, 1, 2, 3])
    marks = [u-1 for u in x]
    lengths = {}
    fourth = -12-18
    for i, j in combinations(range(4), 2):
        a = len(neighbors[i] & neighbors[j])
        assert not a or a % 2 == 1
        lengths[i, j] = a
        fourth += (3*(a*a-1)//4 if a else 0)-12*marks[i]*marks[j]
    for i, j, k in combinations(range(4), 3):
        triple = len(neighbors[i] & neighbors[j] & neighbors[k])
        b = lengths[i, j]+lengths[i, k]+lengths[j, k]-2*triple
        assert b >= 1 and b % 2
        fourth += 3*b-9+12*(marks[i]+marks[j]+marks[k])
    if attachments:
        parent, = attachments
        fourth -= 12*marks[parent]
    assert fourth >= (6 if attachments else 30)
    return fourth


def detect(word, signs, info):
    """Apply (2) to one summand. Retain the graph witness on every outcome."""
    ns, _, over = sparse["two"]["directed"](word, signs)
    pairs = [(u-1, v-1) for u, v in info["pairs"]]
    n = len(pairs)
    outside = {i for i, s in enumerate(signs) if s > 0}.difference(*pairs)
    isolates = {j for j in outside if not ns[j] & outside}
    neighbors = [ns[u] & isolates for u, _ in pairs]
    margins = [b-int(v in ns[u])-len(row)
               for (u, v), b, row in zip(pairs, info["negative_lengths"], neighbors)]
    attachments = []
    lower = 2*n
    exact = True
    gap = None
    if info["v2"] == info["v3"] == 0:
        # Bound each u_B by the remaining budget in the variation identity.
        gap = info["triangles"]+1-info["cycle_rank"]-info["length_cost"]
    for block in sparse["components"](outside-isolates, ns):
        degree, loss = positive_degree(word, block, ns, over, gap)
        lower += degree
        exact = exact and not loss
        for i, (u, _) in enumerate(pairs):
            if ns[u] & block:
                margins[i] -= loss
                attachments.append(i)
    result = dict(info, degree_margins=margins)
    if gap is not None:
        result.update(trees["detect"](pairs, ns, outside, info, sparse["components"]))
        if outside == isolates:
            result.update(bouquets["detect"](info, neighbors, sparse["components"]))
    tied = {i for i, w in enumerate(margins) if w == 0}
    if min(margins) >= 0 and not tied.intersection(attachments):
        # If common isolates add new conflicts, the graph in (4) may
        # differ from the original chord graph. Skip that optional test.
        if all(pairs[j][0] in ns[pairs[i][0]] or not neighbors[i] & neighbors[j]
               for i, j in combinations(tied, 2)):
            factor = chord_sum(word, {pairs[i][0] for i in tied})
            result["degree_factor"] = factor
            if factor:
                result["degree" if exact else "degree_lower_bound"] = lower
                result["result"] = "Jones differs from one"
                return result
    if n == 4 and len(info["edges"]) == 6 and gap is not None and attachments:
        fourth = four_clique([-d//2 for d in info["D"]], neighbors, attachments)
        if "fourth" in result:
            assert result["fourth"] == fourth
            return result
        return dict(result, result="Jones differs from one", order=4,
                    fourth=fourth, coefficient=fourth)
    return result


def self_test():
    cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
    base = [4, 0, 1, 4, 5, 2, 3, 5, 0, 1, 2, 3]

    def compare(chords, lengths, top, lead, fourth=None):
        word, signs = sparse["expand"](chords, [0]*4, lengths)
        info = sparse["analyze"](word, signs)
        proof = detect(word, signs, info)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        assert proof["result"] == "Jones differs from one"
        assert (max(poly), poly[top]) == (top, lead)
        if fourth is None:
            assert proof["degree"] == top
        else:
            assert info["v2"] == info["v3"] == proof["degree_factor"] == 0
            assert fourth == proof["coefficient"]
            assert 24*fourth == sum(j**4*a for j, a in poly.items())
        return proof

    # One tie cancels the top power, two adjacent ties reverse its sign.
    compare(base, [1, 3, 5, 7], 3, 1, 30)
    assert compare(base, [1, 1, 5, 5], 8, -1)["degree_factor"] == -1
    # A single label on all four pairs corrects each of the four triples.
    compare([4, 0, 1, 2, 3]*2, [1, 3, 5, 7], 3, 1, 30)
    # One positive triangle. Vary both the parent and the attachment set.
    for j, count, top, fourth in [(0, 2, 12, None), (1, 3, 10, 6), (3, 2, 10, 18)]:
        chords = base.copy()
        p = chords.index(j)
        row = [6, 7, 8]*2
        row.insert(count, j)
        chords[p:p+1] = row
        lengths = [1, 5, 5, 7]
        lengths[j] += count
        compare(chords, lengths, top, -1, fourth)

    # Positive diagrams, including a nonzero loss and a sharp size bound.
    for word in ([0, 1, 2]*2, [0, 1, 2, 3, 1, 0, 3, 2],
                 flow["gauss_word"](3, [1, 2]*4), flow["gauss_word"](4, [1, 2, 3]*3)):
        n = len(word)//2
        ns, _, over = sparse["two"]["directed"](word, [1]*n)
        degree, loss = positive_degree(word, set(range(n)), ns, over)
        top = max(flow["evaluate"](*flow["binary_data"](word, [1]*n)))
        assert degree <= top <= degree+loss
    assert degree+loss > top

    # Complete graphs with both low invariants zero and all margins positive.
    for n in (7, 8, 15):
        x = list(range(n))
        x[n-6], x[n-5], x[n-1] = n-7, n-3, n-2
        word, signs = sparse["expand"](([n]+list(range(n)))*2, [0]*n,
                                       [2*n-1-2*u for u in x])
        proof, = cycles["analyze"](word, signs)["summands"]
        assert proof["v2"] == proof["v3"] == 0 and proof["degree"] == 2*n
        assert min(proof["degree_margins"]) == 2


if __name__ == "__main__":
    self_test()
    print("Verified degree bounds, leading signs and the fourth coefficient for K4.")
