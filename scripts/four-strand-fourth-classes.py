"""Finite linear parts and exceptional representatives in four-strand-fourth-classes.md."""
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-fourth-group.py")))
I, ONE, ZERO, X, Y, Z, FULL = (lib[k] for k in ("I", "ONE", "ZERO", "X", "Y", "Z", "FULL"))
group, linear, standard, fold = (lib[k] for k in ("group", "linear", "standard", "fold"))
jet, determinant, height = (lib[k] for k in ("jet", "determinant", "height"))
inverse, conjugate, comm, lift = (lib[k] for k in ("inverse", "conjugate", "comm", "lift"))

ROWS = [
    # base, representative of fold, trace of fold, trace on quotient, orbit size in Q8
    ("caB", "aaB", ZERO, 1+I, 2),
    ("bcABa", "a", 1+I, ZERO, 4),
    ("cab", "aab", ZERO, -1+I, 2),
    ("cabAb", "aabAb", -1+I, ZERO, 4),
]
L = lift("XyyX")
P = lift("xYxy")


def trace(m):
    return sum(row[j] for j, row in enumerate(m))


def knot(w):
    p = list(range(4))
    for j in w.lower():
        k = "abc".index(j)
        p[k], p[k+1] = p[k+1], p[k]
    return p[p[0]] != 0 and p[p[p[p[0]]]] == 0


def dot_det(w):
    # Derivative of det(I-B), by multilinearity in the rows.
    r, d = jet(w)
    rows = [tuple(int(j == k)-a for k, a in enumerate(row)) for j, row in enumerate(r)]
    return sum(determinant(rows[:j]+[tuple(-x for x in d[j])]+rows[j+1:])
               for j in range(3))


def check_finite():
    g = group(("a", "b"))
    h = group((X, Y))
    assert len(g) == 96 and len(h) == 8
    for target, det in ((1+I, I), (-1+I, -I)):
        expected = {u for _, _, u, t, _ in ROWS if u+t == target}
        actual = {trace(m) for m, f in g.items() if determinant(m) == det
                  for k in h.values() if knot(k+f) and trace(linear(k+f))+trace(m) == target}
        assert actual == expected
    for base, f, u, t, size in ROWS:
        m = linear(f)
        assert knot(base) and linear(fold(base)) == m
        assert trace(m) == u and trace(linear(base)) == t
        assert {linear(conjugate(s, f)) for s in g.values()} == {
            r for r in g if determinant(r) == determinant(m) and trace(r) == u}
        possible = {linear(k+f) for k in h.values() if knot(k+f) and trace(linear(k+f)) == t}
        assert len(possible) == size
        assert possible == {linear(conjugate(k, base)) for k in h.values()}
        scale = -2*(1-I)*(I if u+t == 1+I else ONE)
        assert dot_det(base) == scale
        if u+t == -1+I:
            central = FULL*(2 if t != ZERO else 4)
            assert dot_det(inverse(central)+base) == -7*scale


def check_exceptions():
    assert standard("caB") == (((I, ZERO), (I, ONE)), (ONE, -I))
    assert standard("cab") == (((I, ZERO), (ONE, -ONE)), (-I, I))
    assert standard(P) == (linear(""), (ZERO, 1-I))
    assert dot_det("cab"+P) == -3*(-2*(1-I))
    w = L+P+conjugate(inverse(Z), P)
    assert standard(w) == (linear(""), (-1+I, ONE+ONE))
    assert height(comm(w, "caB")) == ONE*(-8)


if __name__ == "__main__":
    check_finite()
    check_exceptions()
    print("Fourth powers: 4 linear orbits, 2 exceptional translations, 6 normalized classes")
