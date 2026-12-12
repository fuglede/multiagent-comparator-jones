"""Group and trace checks for notes/four-strand-cube-abelian.md."""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-cube-classes.py")))
image, orbit, left, compose = (lib[k] for k in ("image", "orbit", "left", "compose"))
minus, add, mul, trace, matmul = (lib[k] for k in ("minus", "add", "mul", "trace", "matmul"))
response, Z = lib["response"], lib["Z"]
FULL = "abc"*4


def inverse(word):
    return word[::-1].swapcase()


def subgroup(*words):
    found = {image("")}
    queue = list(found)
    for x in queue:
        for w in words:
            y = left(w, x)
            if y not in found:
                found.add(y)
                queue.append(y)
    return found


def gram(x, y):
    # Three times tr(P_x P_y), with P_x = (x-I)/(omega-1).
    numerator = minus(add(trace(matmul(x, y)), (len(x), 0)), add(trace(x), trace(y)))
    return mul((1, 1), numerator)


def check_basis(reflections):
    assert len(subgroup("a", "c", Z)) == 54
    assert len(reflections) == 12
    assert sorted(Counter(x[1] for x in reflections).values()) == [3]*4
    for x, y in product(reflections, repeat=2):
        same = x[1] == y[1]
        assert gram(x[0], y[0]) == ((3 if x == y else 0 if same else 1), 0)
        assert gram(x[1], y[1]) == ((3 if same else 1), 0)


def cycles(word, reflections):
    todo = set(reflections)
    back = image(inverse(word))
    while todo:
        start = todo.pop()
        x = compose(left(word, start), back)
        cycle = {start}
        while x != start:
            todo.remove(x)
            cycle.add(x)
            x = compose(left(word, x), back)
        yield cycle


def folded_change(u, base):
    return mul((-2, -1), minus(trace(compose(u, base)[1]), trace(base[1])))


def check_lines(reflections):
    # (representative, first and second cycle, common label, lengths, change in folded slope)
    rows = [
        ("aBc", "b", "bcB", (0, -1), (2, 3), (2, -2)),
        ("abC", "a", "abA", (0, 1), (3, 3), (2, -2)),
        ("abc", "a", "bcB", (-1, 0), (4, 2), (-2, -4)),
        (Z+"c", "a", "b", (-2, -1), (1, 6), (2, -2)),
    ]
    for word, u, v, label, sizes, delta in rows:
        base = image(word)
        x, y = image(u), image(v)
        parts = list(cycles(word, reflections))
        assert len(parts) == 4 and all(image(g) in reflections for g in (u, v))
        labels = [response(next(iter(c)), base) for c in parts]
        assert len(set(labels)) == 3 and labels.count(label) == 2
        a, b = [next(c for c in parts if r in c) for r in (x, y)]
        assert a != b and (len(a), len(b)) == sizes
        assert response(x, base) == response(y, base) == label
        assert minus(folded_change(x, base), folded_change(y, base)) == delta
    base = image(Z+"c")
    assert response(image("c"), base) == (0, -1)
    assert response(image(Z+"bcB"+inverse(Z)), base) == (0, 1)


def check_special(reflections):
    word = Z + inverse(FULL)
    base = image(word)
    assert base in orbit(image("aBcbb")) and len(orbit(base)) == 9
    assert len(subgroup("a", "b", FULL)) == 72
    labels = {(1, 2): 4, (-1, 0): 8}
    assert Counter(response(x, base) for x in reflections) == labels
    lib["check_totals"](word, 3, labels, (0, 3))
    parts = list(cycles(word, reflections))
    folded = {u[1] for u in reflections}
    for r in folded:
        matches = [c for c in parts if {u[1] for u in c} == {r}]
        assert sorted(len(c) for c in matches) == [1, 2]
        for c in matches:
            label = (1, 2) if len(c) == 1 else (-1, 0)
            assert all(response(u, base) == label for u in c)
    # a and b have order three, so the permutation group is even.
    perms = set()
    for g in lib["normal_forms"]():
        if "c" not in g.lower():
            x, y = image(g)[1], image(inverse(g))[1]
            perm = tuple(matmul(matmul(x, u), y) for u in sorted(folded))
            assert set(perm) == folded
            perms.add(perm)
    assert len(perms) == 12


if __name__ == "__main__":
    mirrors = orbit(image("a"))
    check_basis(mirrors)
    check_lines(mirrors)
    check_special(mirrors)
    print("12 cube coordinates, four one-parameter rows, one simultaneous A4 action")
