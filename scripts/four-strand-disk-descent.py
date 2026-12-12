"""Constructive disk-stabilizer steps in notes/four-strand-arc-algorithm.md.

Inputs are integer Laurent polynomials in y, as dictionaries exponent ->
nonzero coefficient. Clear denominators of an input line before calling
loss_or_axes. A matrix is a pair of rows, each with two entries.
"""
from pathlib import Path
from runpy import run_path

shared = run_path(str(Path(__file__).with_name("four-strand-shared-crossing.py")))
arc = shared["arc"]
add, mul, divide = (arc[name] for name in ("add", "mul", "divide"))
R = (({1: 1, 0: 1, -1: 1}, {3: -1, 2: -1, 1: -1, 0: -1}),
     ({-1: 1, -2: 1}, {1: -1, 0: -1, -1: -1}))


def shift(p, k):
    return {i+k: a for i, a in p.items()}


def step(v, k):
    """Apply R C^k."""
    a, b = v
    return tuple(add(mul(x, shift(a, k)), mul(z, b)) for x, z in R)


def height(v):
    a, b = v
    return max([i-2 for i in a]+list(b))


def recognize(matrix):
    """Return (p,i1,...,q) representing C^p R C^i1 ... R C^q, or None."""
    (a, b), (c, d) = matrix
    if not d:
        return None
    limit = (max(d)-min(d))//2
    exponents = []
    while True:
        if not b and not c and len(a) == 1 and d == {0: 1} and a[max(a)] == 1:
            return tuple(exponents+[max(a)])
        if len(exponents) == limit or not (a and b and c and d):
            return None
        # The leading row degrees of D S D^-1 differ by the first exponent.
        p = max(max(a), max(b)-2)-max(max(c)+2, max(d))
        if p == 0 and exponents:
            return None
        exponents.append(p)
        a, c = step((a, c), -p)
        b, d = step((b, d), -p)


def loss_or_axes(v):
    """Return an upper bound on degree loss, or a witness for an eigenline.

    A witness is (axis, path, shift). Apply R C^k for each k in path,
    in order, then C^shift. The result is on an eigenline of axis.
    """
    if not any(v):
        raise ValueError("A line needs a nonzero column")
    path = []
    seen = {}
    loss = bound = 0
    while True:
        a, b = v
        if not a or not b:
            return "C", tuple(path), 0
        h = height(v)
        key = tuple(tuple(sorted(shift(p, -h).items())) for p in v)
        if path and key in seen:
            start = seen[key]
            cycle = path[start:]
            assert set(cycle) in ({1}, {-1})
            return "Omega", tuple(path[:start]), (0 if cycle[0] == 1 else -1)
        if path:
            seen[key] = len(path)
        q = max(b)-max(a)+2
        # Any other final power loses at most |q| with no later loss.
        bound = max(bound, loss+abs(q))
        if (path and q == 0) or a[max(a)] != b[max(b)]:
            return bound
        path.append(q)
        v = step(v, q)
        loss += 1+max(q, 0)+h-height(v)


def check_witness(v, result):
    axis, path, k = result
    for i in path:
        v = step(v, i)
    a, b = shift(v[0], k), v[1]
    if axis == "C":
        assert bool(a) != bool(b)
    else:
        assert axis == "Omega" and b
        assert a == shift(b, 1) or a == add(shift(b, 2), b)


def disk_matrix(powers, exponent):
    """Independently obtain the two plane columns from the three-dimensional word."""
    word = shared["signed"](shared["lift"](powers, exponent))
    cols = [arc["burau_column"](word, j) for j in (1, 2, 3)]
    line = shared["LINE"]
    images = [cols[2], [add(a, mul(line, b), shift({i: -v for i, v in c.items()}, 1))
                        for a, b, c in zip(*cols)]]
    result = []
    for _, x, z in images:
        second = divide(x, line)
        first = add(z, shift(second, 1))
        result.append((shift(first, -2*exponent), shift(second, -2*exponent)))
    return tuple(zip(*result))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    # Both coordinate axes and both Omega eigenlines, with a nontrivial translate.
    for seed in (({0: 1}, {}), ({}, {0: 1}), ({1: 1}, {0: 1}), ({2: 1, 0: 1}, {0: 1})):
        v = seed
        for k in (3, -2, 7):
            v = step(v, k)
        check_witness(v, loss_or_axes(v))
    for name, g in shared["G"].items():
        bounds = [loss_or_axes(shared["column"](s)[1]) for s in (g, shared["inverse"](g))]
        assert all(isinstance(b, int) for b in bounds)
        print(name, "degree loss bounds", *bounds)
    assert recognize((({1: 1}, {}), ({}, {1: 1}))) is None
    assert recognize(R) == (0, 0)
    count = 0
    for row in shared["gram_rows"]():
        kind, _, m, _, _, _ = row
        for powers in shared["survivors"](row):
            matrix = disk_matrix(powers, m-(kind == "all"))
            assert recognize(matrix) == powers
            count += 1
    assert count == 23
    print(count, "stabilizer words recovered by row degrees")


if __name__ == "__main__":
    main()
