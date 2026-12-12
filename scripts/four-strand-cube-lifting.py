"""Exact coefficient checks for notes/four-strand-cube-lifting.md."""
from itertools import product
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-cube-classes.py")))
image, orbit, trace = (lib[k] for k in ("image", "orbit", "trace"))
matmul, minus, mul = (lib[k] for k in ("matmul", "minus", "mul"))
identity = lib["identity"](3)
Z = lib["Z"]
ROWS = [
    # base, folded trace, conjugators in order one, and expected columns for q=1,2,3
    ("aBc", (-1, -1), ("b", "cb"),
     [((-1, -2), (-2, -1)), ((2, 1), (1, -1)), ((-3, 0), (-2, -1))]),
    ("abC", (1, 1), ("", "b"),
     [((-1, -2), (-2, -1)), ((2, 1), (1, -1)), ((1, 2), (2, 1))]),
    ("abc", (0, 0), ("b", "cb"),
     [((-2, -1), (-1, 1)), ((1, -1), (-1, -2)), ((0, 3), (-1, 1))]),
    (Z+"c", (-1, -1), ("", "B"),
     [((1, -1), (2, 1)), ((1, 2), (1, -1)), ((-1, 1), (0, 3))]),
]


def matrix(word):
    return image(word)[0]


def sub(x, y):
    return tuple(tuple(minus(a, b) for a, b in zip(u, v)) for u, v in zip(x, y))


def bracket(x, y):
    return sub(matmul(x, y), matmul(y, x))


def leading(r):
    x, y = (sub(matrix(s), identity) for s in (r, "b"))
    even = bracket(x, y)
    odd = bracket(x, even)
    assert bracket(x, bracket(y, even)) == tuple(
        tuple(mul((0, 1), a) for a in row) for row in even)
    return x, even, odd


def change(base, d, g):
    back = matrix(g[::-1].swapcase())
    return trace(matmul(matmul(matrix(g), d), matmul(back, base)))


def check():
    group = {image(g)[1] for g in lib["normal_forms"]() if "c" not in g.lower()}
    assert len(group) == 24
    ds = [sub(x, y) for x, y in zip(leading("a"), leading("c"))]
    for word, folded, first, expected in ROWS:
        base, u = image(word)
        assert trace(u) == folded
        lifts = {x[1] for x in orbit(image(word))}
        assert lifts == {v for v in group if trace(v) == folded}
        for d, gs, pair in zip(ds, (first, ("A", "b"), ("A", "b")), expected):
            assert tuple(change(base, d, g) for g in gs) == pair
            (a, b), (c, e) = pair
            assert (a+b) % 3 == (c+e) % 3 == 0 and abs(a*e-b*c) == 3
    # Scalar folded matrices are exceptional and mutually distinct.
    scalars = {image("")[1], image("aBcbb")[1]}
    assert {trace(x) for x in scalars} == {(2, 0), (-2, 0)}
    assert all(v in scalars for v in group if trace(v) in {(2, 0), (-2, 0)})
    for s, d in product(scalars, [image("a")[1], image("b")[1]]):
        assert matmul(s, d) == matmul(d, s)


if __name__ == "__main__":
    check()
    print("4 folded conjugacy tests and 12 bases of the Eisenstein ideal (1 - omega)")
