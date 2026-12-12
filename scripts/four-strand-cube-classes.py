"""Exact finite group calculation for notes/four-strand-cube-classes.md.

All scalars are pairs of integers in the basis (1, omega), omega^2+omega+1=0.
The inputs are the 27*24 normal forms from the presentation, independent of
the lengths of the braids being tested. No knot diagrams are enumerated.
"""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path

ZERO = (0, 0)
ONE = (1, 0)
Z = "ab" * 3

# Writhe, representative, class size, number of reflections by derivative,
# required signed totals of cubes. Derivatives are divided by three.
TABLE = [
    (1, "aBc", 36, {(0, 1): 6, (0, -1): 5, (2, 1): 1}, (0, 0, 0)),
    (1, "abC", 72, {(0, 1): 6, (0, -1): 3, (2, 1): 3}, (0, 0, 0)),
    (3, "abc", 54, {(-1, 0): 6, (1, 2): 4, (1, 0): 2}, (0, 0, 0)),
    (3, "aBcbb", 9, {(-1, 0): 8, (1, 2): 4}, (0, 0)),
    (-5, Z + "c", 36, {(-2, -1): 7, (0, -1): 2, (0, 1): 3}, (-1, -2, -1)),
]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


def mul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1]


def total(xs):
    a = b = 0
    for i, j in xs:
        a += i
        b += j
    return a, b


def identity(n):
    return tuple(tuple(ONE if i == j else ZERO for j in range(n)) for i in range(n))


def step(matrix, k):
    n = len(matrix)
    if n == 2 and k == 2:
        k = 0
    rows = list(matrix)
    rows[k] = tuple(add(mul((0, 1), minus(matrix[k][j], matrix[k-1][j] if k else ZERO)),
                        matrix[k+1][j] if k+1 < n else ZERO) for j in range(n))
    return tuple(rows)


def left(word, state):
    for letter in word[::-1]:
        k = "abc".index(letter.lower())
        # Only for values, each inverse is the square at omega.
        for _ in range(2 if letter.isupper() else 1):
            state = step(state[0], k), step(state[1], k)
    return state


def image(word):
    return left(word, (identity(3), identity(2)))


def matmul(x, y):
    return tuple(tuple(total(mul(a, b) for a, b in zip(row, col))
                       for col in zip(*y)) for row in x)


def compose(x, y):
    return matmul(x[0], y[0]), matmul(x[1], y[1])


def trace(matrix):
    return total(row[i] for i, row in enumerate(matrix))


def value(state):
    return total([ONE, trace(state[0]), trace(state[0]), trace(state[1])])


def orbit(state):
    generators = [(a, image(a.upper())) for a in "abc"]
    found = {state}
    queue = [state]
    for x in queue:
        for a, inv in generators:
            y = compose(left(a, x), inv)
            if y not in found:
                found.add(y)
                queue.append(y)
    return found


def normal_forms():
    x, v = "cA", "bcAB"
    r, s = x+v[::-1].swapcase(), v[::-1].swapcase()+x
    powers = ["", "a", "A"]
    short = powers+[a+"b"+b for a in powers for b in powers]
    for i, j, k, f in product(range(3), range(3), range(3), short+[Z+g for g in short]):
        yield r*i+s*j+x*k+f


def writhe(word):
    return sum(1 if a.islower() else -1 for a in word)


def specialize(poly):
    powers = (ONE, (0, 1), (-1, -1))
    return total(mul((a, 0), powers[i % 3]) for i, a in poly.items())


@cache
def laurent():
    return run_path(str(Path(__file__).with_name("four-strand-equal-sign-interior.py")))


def defect(word, w):
    # Use the actual signed Laurent word for the slope of each representative.
    lib = laurent()
    plus, times, sub, tr = (lib[k] for k in ("add", "mul", "sub", "trace"))
    letters = lib["signed"](word)
    r = {1: 1, -1: 1}
    folded = sub(tr([i//3 if abs(i) == 3 else i for i in letters]), {0: 1})
    lhs = plus(sub(times(r, r), plus(r, {0: 1})), times(sub({0: 1}, r), tr(letters)), folded)
    j = -(w+1)//2
    target = {j: (-1)**(j % 2), j+1: -(-1)**(j % 2)}
    diff = sub(lhs, target)
    assert specialize(lhs) == value(image(word)) == specialize(target)
    return specialize({i: i*a for i, a in diff.items()})


def response(reflection, base):
    # Divide the trace difference by omega-1 using 3/(omega-1) = -2-omega.
    d = mul((-2, -1), minus(value(compose(reflection, base)), value(base)))
    assert not d[0] % 3 and not d[1] % 3
    return d[0]//3, d[1]//3


def check_totals(word, w, counts, totals):
    labels = list(counts)
    assert len(labels) == len(totals)
    assert 3*sum(totals) == w-writhe(word)
    assert add(defect(word, w), total(mul(label, (3*k, 0))
                                      for label, k in zip(labels, totals))) == ZERO
    # Affine independence makes these the only totals.
    if len(labels) == 3:
        a, b, c = labels
        x, y = minus(a, c), minus(b, c)
        assert x[0]*y[1] != x[1]*y[0]
    else:
        assert len(labels) == 2 and labels[0] != labels[1]


def main():
    group = {image(g): writhe(g) % 3 for g in normal_forms()}
    assert len(group) == 648
    reflections = orbit(image("a"))
    assert len(reflections) == 12
    seen = set()
    for w, word, size, counts, totals in TABLE:
        base = image(word)
        row = orbit(base)
        assert len(row) == size and not row & seen
        assert all(group[x] == w % 3 and value(x) == value(base) for x in row)
        seen.update(row)
        assert Counter(response(u, base) for u in reflections) == counts
        check_totals(word, w, counts, totals)
        if w == -5:
            assert {u for u in reflections if response(u, base) == (0, -1)} == {
                image("c"), image(Z+"c"+Z[::-1].swapcase())}
            for g in normal_forms():
                if "c" not in g.lower():
                    assert response(image(g+"a"+g[::-1].swapcase()), base) == (-2, -1)
    targets = {(w % 3, value(image(word))) for w, word, *_ in TABLE}
    assert len(targets) == 3
    assert {x for x in group if (group[x], value(x)) in targets} == seen
    print("648 normal forms, 12 reflections, 5 classes and their unique cube totals")


if __name__ == "__main__":
    main()
