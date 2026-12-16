#!/usr/bin/env python3
"""Real zeros and the lowest Jones term on a tree of cliques.

See notes/jones-nested-cliques.md. Indices refer to the zero-based list
of pairs returned by jones-sparse-negative.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path


def pair_forest(part, counts):
    """Odd full support and a forest of even pair multiplicities."""
    block = frozenset(part)
    if counts[block] % 2 != 1 or any(len(s) != 2 or m % 2 for s, m in counts.items()
                                    if s != block):
        return None
    ns = {i: {} for i in part}
    shift = 0
    for s, m in counts.items():
        if s != block:
            i, j = s
            ns[i][j] = ns[j][i] = m
            shift += 1-2*m
    free = {i for i in part if not ns[i]}
    odd, splits = 0, 0
    unseen = set(part)
    while unseen:
        root = unseen.pop()
        order, parent = [root], {root: None}
        for i in order:
            for j in ns[i]:
                if j == parent[i]:
                    continue
                if j not in unseen:
                    return None
                unseen.remove(j)
                order.append(j)
                parent[j] = i
        if len(order) % 2:
            odd += 1
        else:
            # One cut gives two odd components precisely at an odd subtree.
            size = dict.fromkeys(order, 1)
            for i in reversed(order[1:]):
                j = parent[i]
                splits += int(ns[i][j] == 2 and size[i] % 2)
                size[j] += size[i]
    return counts[block], free, shift, odd, splits


def forest_term(part, data):
    """Full active average via the parity of the contracted components."""
    p, free, shift, odd, splits = data
    removable, factor = set(), None
    if odd == 0:
        order, lead = 0, 1
    elif odd == 1:
        if p > 1:
            return None
        order, lead = 1, -1
        removable = free
    elif p >= 3:
        order, lead = 1, 1
    elif odd == 2:
        order, lead = 3, -1-splits
        removable, factor = free, 1+splits
    else:
        order, lead = 2, -1
    return shift+order-p*len(part), lead*(-1)**len(part), removable, factor


def supports(part, neighbors):
    """Reduce laminar families, or recognize overlaps along a forest."""
    block = frozenset(part)
    names = set().union(*(neighbors[i] for i in part))
    counts = Counter(frozenset(i for i in part if z in neighbors[i]) for z in names)
    counts = Counter({s: m for s, m in counts.items() if len(s) >= 2})
    if any(s & t and s-t and t-s for s, t in combinations(counts, 2)):
        if len(part) == 3:
            return "triangle", None
        data = pair_forest(part, counts)
        if data is not None:
            return "forest", data
        return "other", None
    if block not in counts:
        # A missing class of size one has no contribution to remove.
        maximal = [s for s in counts if not any(s < t for t in counts)]
        assert len(maximal)+len(block.difference(*maximal)) == 2
        for s in maximal:
            counts[s] -= 1
        counts[block] = 1
    assert all(m % 2 == int(s == block) for s, m in counts.items())
    return "laminar", +counts


def real_zero(ns, y):
    """Witness from the real zero theorem or the two-neighbor test."""
    for i, v in enumerate(y):
        if v < 0:
            return [i]
        if v == 0:
            tied = sorted(j for j in ns[i] if y[j] == 0)
            ones = sorted(j for j in ns[i] if y[j] == 1)
            if tied or len(ones) >= 2:
                return [i]+(tied[:1] or ones[:2])
    for i, v in enumerate(y):
        tied = sorted(j for j in ns[i] if y[j] == 0)
        if len(tied) > v:
            return [i]+tied[:v+1]
    return None


# A first term is (order at zero, coefficient), with None for zero.
# The additions below have positive inputs, so there is no cancellation.
def plus(*terms):
    powers = [t[0] for t in terms if t]
    if not powers:
        return None
    e = min(powers)
    return e, sum(t[1] for t in terms if t and t[0] == e)


def times(x, y, shift=0):
    if x and y:
        return x[0]+y[0]+shift, x[1]*y[1]
    return None


def combine(left, right):
    """Equation (3) at zero. The first term of 1/D is t."""
    a, b = left
    c, d = right
    return (plus(times(a, c), times(b, d, 1)),
            plus(times(a, d), times(b, c), times(b, d)))


def triangle(part, neighbors):
    """First term of (8) on a nonlaminar triangle."""
    k = len(set.intersection(*(neighbors[i] for i in part)))
    lens = [len(neighbors[i] & neighbors[j])-k for i, j in combinations(part, 2)]
    r = sum(lens)
    terms = Counter({0: 1})
    for i in (-1, 1):  # Multiply by J = t + 1/t.
        for v in lens:
            terms[r-v+i] += 1
        terms[r-k+i] -= 1
        for j, weight in [(-1, 1), (0, -2), (1, 1)]:
            terms[r+i+j] += (-1)**(k+1)*weight
    e = min(i for i, a in terms.items() if a)
    assert e <= 2 and r-max(lens) >= 2
    return e-2*k-2*r+2, terms[e]


def laminar(part, counts):
    """Block order, coefficient, removable vertices and marked edge factor."""
    block = frozenset(part)
    p = counts[block]
    inputs = {}
    single_free = False
    for s in sorted(counts, key=len):
        children = [a for a in inputs if a < s]
        free = s.difference(*children)
        pair = ((0, 1), None)
        for a in children:
            pair = combine(pair, inputs.pop(a))
        if s == block:
            break
        single_free |= len(free) == 1
        for _ in free:
            pair = combine(pair, (None, (0, 1)))
        m = counts[s]
        inputs[s] = (times(pair[0], (0, 1), -m*len(s)),
                     times(pair[1], (0, 1), -m*(len(s)-1)))

    # The odd full support is the only subtraction.
    h = len(free)
    if single_free and (h <= 1 or (h == 2 and p == 1)):
        return None
    a, b = pair
    e, c = plus(a, b)
    removable = set()
    factor = None
    if h == 0:
        order, lead = 0, c
    elif h == 1:
        if b and 1+b[0] < p+e:
            order, lead = 1+b[0]-e, b[1]
        else:
            assert not b or p+e < 1+b[0]
            order, lead = p, -c
            removable = free
    elif p >= 3:
        order, lead = 1, c
    elif h == 2:
        assert c == 1 and (not b or b[0] >= e+1)
        factor = 1+(b[1] if b and b[0] == e+1 else 0)
        order, lead = 3, -factor
        removable = free
    else:
        order, lead = 2, -c
    return e+order-p*len(part), lead*(-1)**len(part), removable, factor


def independent_sum(forest, allowed, denominators):
    """Sum (10) iteratively, without dividing by any subtree value."""
    result = Fraction(1)
    unseen = set(allowed)
    while unseen:
        root = unseen.pop()
        order = [root]
        children = {}
        for i in order:
            children[i] = forest[i] & unseen
            unseen.difference_update(children[i])
            order.extend(children[i])
        total, omitted = {}, {}
        for i in reversed(order):
            omitted[i] = prod(total[j] for j in children[i])
            total[i] = omitted[i]-Fraction(1, denominators[i])*prod(
                omitted[j] for j in children[i])
        result *= total[root]
    return result


def detect(ns, parts, y, neighbors):
    """Caller checks the graph, clique supports and outside independence."""
    families = [supports(part, neighbors) for part in parts]
    if any(kind == "other" and len(part) > 4 for (kind, _), part in zip(families, parts)):
        return {}
    witness = real_zero(ns, y)
    if witness:
        return dict(result="Jones differs from one", positive_real_zero=witness)
    n = len(ns)
    forest = [set() for _ in ns]
    denominators = [1]*n
    eligible = set(range(n))
    low, coeff = -2*sum(y), 1
    single_marks = []
    for part, (kind, family) in zip(parts, families):
        if kind == "other":
            return {}
        if kind == "triangle":
            e, c = triangle(part, neighbors)
            removable, factor = set(), None
        else:
            local = forest_term(part, family) if kind == "forest" else laminar(part, family)
            if local is None:
                return {}
            e, c, removable, factor = local
        low += e
        coeff *= c
        eligible.difference_update(set(part)-removable)
        if factor is not None:
            for i in removable:
                denominators[i] *= factor
                forest[i].update(removable-{i})
            if len(removable) == 1:
                single_marks.extend(removable)
    singles = Counter(single_marks)
    for i, row in enumerate(forest):
        if len(row)+singles[i] > 2*y[i]+1:
            return {}
        if len(row)+singles[i] != 2*y[i]+1:
            eligible.discard(i)
    correction = independent_sum(forest, eligible, denominators)
    if not correction:
        return {}
    coeff *= correction
    assert coeff.denominator == 1
    proof = dict(eligible=sorted(eligible), single_marks=sorted(single_marks), marked_edges=[
        (i, j) for i, row in enumerate(forest) for j in sorted(row) if i < j],
        factor=[correction.numerator, correction.denominator])
    result = dict(nested_cliques=proof, lowest_degree=low, lowest_coefficient=int(coeff))
    if low or coeff != 1:
        result["result"] = "Jones differs from one"
    return result


def example(sparse, x, blocks):
    """Insert each clique at one endpoint of its attachment chord.

    Each entry gives the vertex order (attachment first), full multiplicity
    and a list of (left, right, multiplicity) on inclusive index intervals.
    Intervals in a single copy of the word must be nested or disjoint.
    """
    base = [0, 0]
    n = len(x)
    name = n
    for part, p, extra in blocks:
        full = list(range(name, name+p))
        name += p
        copies = [list(part), list(part[1:])]
        for left, right, m in sorted(extra, key=lambda a: a[1]-a[0], reverse=True):
            labels = list(range(name, name+m))
            name += m
            row = copies[left % 2]
            i, j = row.index(part[left]), row.index(part[right])
            row[i:j+1] = labels+row[i:j+1]+labels[::-1]
        k = base.index(part[0])
        base[k:k+1] = copies[1]+full+copies[0]+full[::-1]
    rows = sparse["flow"]["interlacement"](base)
    lengths = [2*((rows[i] % (1 << n)).bit_count()-a)+(rows[i] >> n).bit_count()
               for i, a in enumerate(x)]
    assert min(lengths) >= 1
    return sparse["expand"](base, [0]*n, lengths)


def chain(sparse, count):
    blocks = [(list(range(3*j, 3*j+4)), 1, [(i, i+1, 2) for i in range(3)])
              for j in range(count)]
    return example(sparse, [0]+[1, 2, 3]*count, blocks)


def chain_polynomials(sparse, count):
    """Recover the two boundary colors from four ordinary binary state sums."""
    flow = sparse["flow"]
    add, shift, mul = [flow[key] for key in ("add", "shift", "mul")]
    block = [([0, 1, 2, 3], 1, [(i, i+1, 2) for i in range(3)])]
    states = [[flow["evaluate"](*flow["binary_data"](
        *example(sparse, [a, 1, 2, b], block))) for b in (0, 1)] for a in (0, 1)]

    def split(row):
        # Invert [[1,1],[1,t^2]], carrying t^2-1 in the denominator.
        v, w = row
        return add(shift(v, 2), shift(w, 0, -1)), add(w, shift(v, 0, -1))

    matrix = list(zip(*(split(row) for row in states)))
    matrix = list(zip(*(split(row) for row in matrix)))
    den = {0: 1, 2: -2, 4: 1}
    row = [add(*col) for col in zip(*matrix)]
    # At shared x=3 remove the extra site weight and insert t^6 when active.
    # The two multipliers are 1/H and t^6/(1-H).
    factor = [{0: 1, 1: 1, 3: -1, 4: -1}, {7: 1, 8: 1, 9: 1, 10: 1}]
    next_den = mul(den, {1: 1, 3: 1, 4: -1, 6: -1})
    for j in range(count):
        if j:
            row = [add(*(mul(mul(row[i], factor[i]), matrix[i][k]) for i in (0, 1)))
                   for k in (0, 1)]
            den = mul(den, next_den)
        numerator = add(row[0], shift(row[1], 6))
        poly = {}
        lo, hi = min(numerator)-min(den), max(den)
        while numerator:
            k = max(numerator)-hi
            assert k >= lo and abs(den[hi]) == 1
            poly[k] = numerator[k+hi]*den[hi]
            numerator = add(numerator, shift(den, k, -poly[k]))
        yield poly


def self_test(cycles):
    sparse, flow = cycles["sparse"], cycles["flow"]

    def inspect(data):
        result = cycles["analyze"](*data)
        part, = result["summands"]
        assert not result["erased"] and part["v2"] == part["v3"] == 0
        assert result["result"] == "Jones differs from one"
        return part

    def compare(data, expect_tie=False):
        part = inspect(data)
        form = flow["binary_data"](*data)
        assert len(form[1]) <= 14
        poly = flow["evaluate"](*form)
        if expect_tie:
            assert "lowest_degree" not in part
            assert (min(poly), poly[min(poly)]) == (-17, 2)
        else:
            assert (part["lowest_degree"], part["lowest_coefficient"]) == (
                min(poly), poly[min(poly)])
        return poly

    # Uniform, disjoint, partially and completely cancelling, and crossing supports.
    for n, p, extra in [
        (4, 1, [(0, 1, 2)]), (4, 1, [(0, 1, 2), (2, 3, 2)]),
        (4, 1, [(0, 2, 2)]), (4, 3, [(0, 2, 2)]),
        (4, 1, [(1, 2, 2), (2, 3, 2)]),
        (5, 1, [(i, i+1, 2) for i in range(3)]),
        (5, 1, [(0, 2, 2), (3, 4, 2)])]:
        compare(example(sparse, list(range(n)), [(list(range(n)), p, extra)]))
    compare(example(sparse, list(range(4)), [(list(range(4)), 1, [(0, 1, 2), (1, 2, 2)])]),
            expect_tie=True)
    # Two distinct color classes.
    compare(sparse["expand"]([4, 0, 1, 4, 5, 2, 3, 5, 0, 1, 2, 3], [0]*4, [7, 5, 3, 1]))
    # A nonlaminar triangle. The main interface applies the one-triangle proof
    # first, so exercise the block test independently here.
    tri = sparse["expand"]([3, 0, 1, 3, 4, 2, 0, 4, 5, 1, 2, 5], [0]*3, [6, 4, 2])
    part = cycles["tree"]["degree"]["detect"](*tri, sparse["analyze"](*tri))
    poly = flow["evaluate"](*flow["binary_data"](*tri))
    assert (part["lowest_degree"], part["lowest_coefficient"]) == (
        min(poly), poly[min(poly)]) == (-10, 1)

    for r, poly in enumerate(chain_polynomials(sparse, 7), 1):
        data = chain(sparse, r)
        assert len(data[1]) == 41*r+2
        part = inspect(data)
        assert part["degree_factor"] == 0
        assert (part["lowest_degree"], part["lowest_coefficient"]) == (
            min(poly), poly[min(poly)]) == (-25*r, 1)
        assert (max(poly), poly[max(poly)]) == (6*r-1, 1)
        if r == 1:
            assert compare(data) == poly
    varied = [([0, 1, 2, 3], 1, [(i, i+1, 2) for i in range(3)]),
              ([3, 4, 5, 6, 7], 1, [(i, i+1, 2) for i in range(4)]),
              ([7, 8, 9, 10, 11, 12], 1, [(i, i+1, 2) for i in range(5)])]
    part = inspect(example(sparse, [0, 1, 2, 3, 1, 2, 3, 4, 1, 2, 3, 4, 5], varied))
    assert (part["lowest_degree"], part["lowest_coefficient"]) == (-112, 1)
    # A nested pair in a triple, with three free vertices.
    part = inspect(example(sparse, list(range(6)), [(list(range(6)), 1, [(0, 2, 2), (1, 2, 2)])]))
    assert (part["lowest_degree"], part["lowest_coefficient"]) == (-41, -2)
    # Three distinct active calls to the independence sum.
    path = [{1}, {0, 2}, {1}]
    assert independent_sum(path, range(3), [2, 8, 2]) == Fraction(1, 8)
    assert independent_sum(path, range(3), [2, 4, 2]) == 0
    assert independent_sum(path, [0, 2], [2, 8, 2]) == Fraction(1, 4)
    star = [([0, 1, 2, 3], 1, []), ([0, 4], 1, []), ([4, 5], 1, []), ([4, 6], 1, [])]
    part = inspect(example(sparse, [0, 1, 1, 3, 2, 1, 1], star))
    assert part["positive_real_zero"] == [5, 3, 4]


if __name__ == "__main__":
    self_test(run_path(str(Path(__file__).with_name("jones-sparse-cycles.py"))))
    print("Verified nested and overlapping supports, the real zero test and seven chains.")
