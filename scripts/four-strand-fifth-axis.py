"""Exact certificate for notes/four-strand-fifth-axis.md. Standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

ring = run_path(str(Path(__file__).with_name("four-strand-fifth-spectrum.py")))
E, one, zero, y, r = (ring[k] for k in ("E", "one", "zero", "y", "r"))
H = ring["full_image"]()
mul = ring["product"]
pi = 1 - y
u = 1 - y + y*y
xi = (one, pi, u)
inv_u = -y.bar() * (1+r) * (1+r)
assert inv_u * u == one
T, _ = ring["trace_and_disc"](-2*one)
assert T == (1, -2, -6, -4)


def nonnegative(x):
    """Sign of a + b*r at the original embedding."""
    a, b = x.real()
    c = 2*a - b
    if c >= 0:
        return b >= 0 or c*c >= 5*b*b
    return b > 0 and c*c <= 5*b*b


def conjugate(x):
    a, b = x.real()
    return a - b*(1+r)


def square(x):
    return x*x.bar()


def norm_counts(bound):
    """List x at each squared modulus, bounded at both embeddings."""
    # The sum of the ten squared coefficient differences equals
    # 2 Tr_+(|x|^2). Two of the coefficients are x_i and 0.
    # Cauchy gives 5*x_i^2 <= 4 Tr_+(|x|^2).
    a, b = bound.real()
    twice_trace = 4*a - 2*b
    m = 0
    while 5*(m+1)**2 <= 2*twice_trace:
        m += 1
    assert m <= 8
    groups = defaultdict(list)
    for z in product(range(-m, m+1), repeat=4):
        if 5*sum(c*c for c in z) - sum(z)**2 > twice_trace:
            continue
        x = E(z)
        q = square(x)
        if nonnegative(bound-q) and nonnegative(conjugate(bound-q)):
            groups[q].append(x)
    return groups


def shell(length):
    """Pairs (pi*x,pi*z) with h_2((x,z),(x,z)) = length."""
    bound = (2-r) * length
    by_norm = norm_counts(bound)
    out = set()
    for norm, vectors in by_norm.items():
        others = by_norm.get(bound-norm, ())
        for w in vectors:
            z = (1+r)*w
            for v in others:
                if (v+z).residue() == 0:
                    out.add((v+z, pi*z))
    return out


def act(g, x):
    a, b, c, d = g
    s, t = x
    return a*s + b*t, c*s + d*t


def covering():
    # Coordinates are multiplied by pi throughout.
    root = (pi, zero)
    roots = {act(g, root) for g in H}
    assert len(roots) == 120 and roots == shell(one)
    assert (pi*(1+r), pi*pi*(1+r)) in roots

    def close(x, z):
        # Squared distance 1-r, after undoing the scale pi.
        a, b = x[0]-z[0], x[1]-z[1]
        return square(pi*a-b) + square(r*b) == (2-r)*(2-r)*(1-r)

    neighbors = [x for x in roots if close(x, root)]
    assert len(neighbors) == 12
    triangles = [face for face in combinations(neighbors, 3)
                 if all(close(x, z) for x, z in combinations(face, 2))]
    edges = Counter(edge for face in triangles for edge in combinations(face, 2))
    assert len(triangles) == 20 and len(edges) == 30 and set(edges.values()) == {2}
    # The squared gap is a positive quadratic in x at each t endpoint.
    k = F("1.082")
    assert nonnegative(1000*r - 618) and nonnegative(619 - 1000*r)
    d2 = (2+r)*(2+r)
    assert nonnegative(k.denominator**2*d2 - k.numerator**2*(d2-1))
    for t in (F(4, 5), F(1)):
        def gap(x):
            m2 = F(".809") + F(".191")*((1-x)**2 + x*x)/2
            return (2*k*t)**2*m2 - (1+t*t*(1-F(".19")*x))**2
        c = gap(0)
        b = (gap(1) - gap(-1))/2
        a = gap(1) - b - c
        assert a > 0 and 4*a*c > b*b
    print("120 roots, 20 tetrahedra through a root, covering bound 4/5")


def gram(d):
    e = T*d - T.bar() + d.bar()
    return 1-2*square(d)-square(e) + d*d*e.bar() + d.bar()*d.bar()*e


def gram_candidates():
    # Fourier inversion gives |x_i| <= 4*(21+1)/5 < 18.
    out = set()
    for b, c, e in product(range(-17, 18), repeat=3):
        if (b + 2*c + 3*e) % 5 != 2:
            continue
        for a in range(-17 + (18-b-c-e) % 5, 18, 5):
            d = E((a, b, c, e))
            assert d.residue() == 1
            q = square(d)
            if not nonnegative(1-conjugate(q)) or not nonnegative(441-q):
                continue
            g = gram(d)
            if nonnegative(g) and nonnegative(conjugate(g)):
                out.add(d)
    assert len(out) == 9
    return out


def spectral_bounds(ds):
    rs = [F(".61803"), F(".61804")]
    sins = [F(".95105"), F(".95106")]
    ps = [F(".897"), F(".898")]
    js = [F(".439"), F(".443")]
    for sign, x, s, p, j in zip((1, -1), rs, sins, ps, js):
        assert sign*(1-x-x*x) > 0
        assert sign*((3+x)/4-s*s) > 0
        assert sign*(1-p*p-j*j) > 0
        assert F(".18") < 4*p**3-3*p < F(".21")

    def parts(d, x, s):
        a, b, c, e = d
        return (2*a + b*x - (c+e)*(1+x))/2, (b + (c-e)*x)*s

    for x, s, p in product(rs, sins, ps):
        a, b = parts(T, x, s)
        ch = (a+1-2*p*p)/(2*p)
        assert F("4.37") < ch < F("4.4") and b < 0
        assert (4*(ch-p)**2*(1-p*p) - b*b)*(1 if p == ps[0] else -1) > 0
    h = F(25, 9)
    ch = F("4.4")
    assert ch*(2*h-1) < 21
    assert ch+(ch-F(".18"))*(h-1) < 13
    assert (F("9.6")-ch)/(ch-F(".18")) > F("1.23")
    assert (13-(h-1))**2 > 4*ch*ch*h*(h-1-F("1.23"))
    kept = set()
    for d in ds:
        box = []
        for x, s, p, j in product(rs, sins, ps, js):
            a, b = parts(d, x, s)
            box.append((a*p-b*j, a*j+b*p))
        real, imag = map(min, zip(*box))
        if real > 13 or (real > F("9.6") and imag > 13):
            continue
        kept.add(d)
    assert kept == set(WORDS)
    print("9 Gram candidates, 4 after the spectral inequalities")


# Each tuple gives d in the power basis, each digit j denotes c^j.
WORDS = {
    (4, 3, -2, -4): (
        "1bbaaaabbb3", "1baaabbbaaabb4", "2baaaabb4",
        "2baaabbb4", "3baaaab4", "3bbaaaabbb1",
    ),
    (3, -1, -6, -5): (
        "1bbaaaabbb2", "1baaabbaaabb4", "2bbaaaabbb1", "2abba4bbb4",
    ),
    (-3, -8, -9, -4): (
        "1bbaabb3", "1baaabbbaaabb1", "3bbaabb1", "3aaabbbb1baabbaab1",
    ),
    (-7, -12, -9, -1): (
        "4aabbbaabb1bbaabb1", "1aaabbbaaaa1baaabb1", "2aaabaabba1bbbb1",
        "3aaaabbaa1baaab2", "2aaabbbaa1baaaab1", "2aaabbaaa1baaaab1",
    ),
}


def letters(word):
    return "".join(ch if ch in "abc" else "c"*int(ch) for ch in word)


def folded(word):
    g = (one, zero, zero, one)
    for ch in letters(word):
        g = mul(g, (one, zero, -y, y) if ch == "b" else (y, one, zero, one))
    return g


def standard(word, v):
    x, z, t = v
    for ch in reversed(letters(word)):
        if ch == "a":
            x = y*x + z
        elif ch == "b":
            z = y*(z-x) + t
        else:
            t = y*(t-z)
    return x, z, t


def embedded(g, v):
    d = inv_u*v[2]
    x, z = act(g, (v[0]-d, v[1]-pi*d))
    return x+d, z+pi*d, v[2]


def finish():
    basis = [(one, zero, zero), (zero, one, zero), (zero, zero, one)]
    assert standard("c", xi)[2] * inv_u == 1+pi*(1+r)
    assert square(1+pi*(1+r)) == (2+r)*(2+r)
    for coeffs, words in WORDS.items():
        d = E(coeffs)
        scaled = r*r*r*(square(d)-1)*(3+r)
        length = E(i//5 for i in scaled)
        assert (2-r)*length == r*r*r*(square(d)-1)
        remaining = shell(length)
        print(f"d = {d}, length = {length.real()}, {len(remaining)} vectors,"
              f" {len(words)} orbits")
        for w in words:
            x, z, t = standard(w, xi)
            assert t == u*d
            orbit = {act(g, (x-d, z-pi*d)) for g in H}
            assert len(orbit) == 600 and orbit <= remaining
            remaining -= orbit
            f = folded(w)
            g, = [g for g in H if mul(f, g) == (-one, zero, zero, -one)]
            trace = sum((standard(w, embedded(g, v))[i] for i, v in enumerate(basis)), zero)
            assert trace != T
        assert not remaining
    print("All 20 possible matrices up to conjugation fail the required trace.")


if __name__ == "__main__":
    covering()
    spectral_bounds(gram_candidates())
    finish()
