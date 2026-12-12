"""Gaussian arithmetic and Schreier relations for four-strand-fourth-group.md."""
from dataclasses import dataclass
from functools import cache
from itertools import permutations


@dataclass(frozen=True)
class Gaussian:
    real: int
    imag: int = 0

    def __add__(self, x):
        if isinstance(x, int):
            x = Gaussian(x)
        return Gaussian(self.real+x.real, self.imag+x.imag)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __sub__(self, x):
        return self+(-x)

    def __rsub__(self, x):
        return -self+x

    def __mul__(self, x):
        if isinstance(x, int):
            x = Gaussian(x)
        return Gaussian(self.real*x.real-self.imag*x.imag,
                        self.real*x.imag+self.imag*x.real)

    __rmul__ = __mul__


I = Gaussian(0, 1)
ONE, ZERO = Gaussian(1), Gaussian(0)
V = (ONE, 1-I, -I)
Z, FULL = "ab"*3, "abc"*4
X, Y = "cA", "bcAB"


def inverse(w):
    return w[::-1].swapcase()


def conjugate(g, w):
    return g+w+inverse(g)


def comm(x, y):
    return conjugate(x, y)+inverse(y)


def fold(w):
    return w.replace("c", "a").replace("C", "A")


def identity(n):
    return tuple(tuple(Gaussian(int(j == k)) for k in range(n)) for j in range(n))


def mul(x, y):
    return tuple(tuple(sum(a*b for a, b in zip(row, col))
                       for col in zip(*y)) for row in x)


def determinant(x):
    answer = 0
    for p in permutations(range(len(x))):
        term = (-1)**sum(a > b for j, a in enumerate(p) for b in p[j+1:])
        for j, k in enumerate(p):
            term *= x[j][k]
        answer += term
    return answer


@cache
def jet(w):
    """Standard matrix and y*d/dy at y=i. Inverse letters use actual inverses."""
    if not w:
        return identity(3), ((ZERO,)*3,)*3
    r, d = jet(w[1:])
    k = "abc".index(w[0].lower())
    line = []
    slope = []
    for j in range(3):
        a, b = (r[k-1][j], d[k-1][j]) if k else (ZERO, ZERO)
        u, v = (r[k+1][j], d[k+1][j]) if k < 2 else (ZERO, ZERO)
        if w[0].islower():
            line.append(I*(r[k][j]-a)+u)
            slope.append(I*(r[k][j]-a+d[k][j]-b)+v)
        else:
            line.append(a-I*(r[k][j]-u))
            slope.append(b+I*(r[k][j]-u-d[k][j]+v))
    return (r[:k]+(tuple(line),)+r[k+1:], d[:k]+(tuple(slope),)+d[k+1:])


def action(x, v):
    return tuple(sum(a*b for a, b in zip(row, v)) for row in x)


@cache
def standard(w):
    r, _ = jet(w)
    assert action(r, V) == V
    z = tuple(I*a for a in r[2][:2])
    a = tuple(tuple(r[j][k]-V[j]*z[k] for k in range(2)) for j in range(2))
    return a, z


def linear(w):
    return standard(w)[0]


def derivative(w):
    return action(jet(w)[1], V)


def height(w):
    assert standard(w) == standard("")
    result = I*derivative(w)[2]
    assert derivative(w) == tuple(result*t for t in V)
    return result


def group(generators):
    words = {identity(2): ""}
    queue = list(words)
    for x in queue:
        for a in generators:
            t = mul(x, linear(a))
            if t not in words:
                words[t] = words[x]+a
                queue.append(t)
    return words


def lift(w):
    words = {"x": X, "y": Y, "X": inverse(X), "Y": inverse(Y)}
    return "".join(words[j] for j in w)


def reduce_word(w):
    stack = []
    for j in w:
        if stack and stack[-1] == j.swapcase():
            stack.pop()
        else:
            stack.append(j)
    return "".join(stack)


def cyclic(w):
    w = reduce_word(w)
    while w and w[0] == w[-1].swapcase():
        w = w[1:-1]
    return min((v[j:]+v[:j] for v in (w, inverse(w)) for j in range(len(v))), default="")


def replace(w, rules):
    return reduce_word("".join(rules.get(s, s) if s.islower() else
                               inverse(rules.get(s.lower(), s.lower())) for s in w))


REPS = ("", "x", "y", "X", "Y", "xx", "xy", "xY")
REDUCED = {
    "x": set(), "y": set(), "xy": {"AGCaBgbc"}, "xY": {"AGCacg", "AbCaBc"},
    "xxy": {"AGCgac", "AcgBGCab"}, "xyy": {"AGCaBagbAc", "BCbc"},
}


def check_relations():
    reps = {linear(lift(w)): w for w in REPS}
    assert len(reps) == 8
    edges, gens = {}, {}
    for state, w in reps.items():
        for j in "xy":
            end = mul(state, linear(lift(j)))
            relation = reduce_word(w+j+inverse(reps[end]))
            k = chr(ord("a")+len(gens)) if relation else ""
            if k:
                gens[k] = relation
            edges[state, j] = k
            edges[end, j.upper()] = inverse(k)
    assert len(gens) == 9

    def rewrite(state, w):
        out = ""
        for j in w*4:
            out += edges[state, j]
            state = mul(state, linear(lift(j)))
        return cyclic(out)

    rels = {w: {rewrite(s, w) for s in reps} for w in REDUCED}
    assert rels["x"] == {"AGDI", "E"} and rels["y"] == {"BF", "CH"}
    assert "AHDF" in rels["xy"]
    rules = {"e": "", "f": "B", "h": "C", "d": "bAc", "i": "AGCaB"}
    for w in rels:
        assert {cyclic(replace(v, rules)) for v in rels[w]} - {""} == REDUCED[w]
    for v, first, second in [
            ("AGCaBgbc", "aCCAcc", "RDrd"),
            ("AcgBGCab", "AACaac", "rDRd"),
            ("AGCaBagbAc", "aCaCAcAc", "RDrd")]:
        assert replace(v, {"g": "CA", "b": "c"}) == first
        assert replace(v, {"a": "", "c": "", "g": "r", "b": "d"}) == second
    return gens


def check():
    assert len(group(("a", "b"))) == 96
    assert len(group((X, Y))) == 8
    assert all(standard(r*4) == standard("") and derivative(r*4) == (ZERO,)*3
               for r in "abc")
    gens = check_relations()
    a, c, d, r = (lift(replace(w, gens)) for w in ("a", "c", "bC", "acg"))
    vectors = [standard(w)[1] for w in (a, c, d, r)]
    assert vectors == [(-1-I, -1+I), (-1+I, ZERO), (-2*I, 2*I), (ZERO, Gaussian(-2))]
    assert abs(determinant([(x.real, x.imag, y.real, y.imag) for x, y in vectors])) == 4
    assert height(comm(a, inverse(c))) == height(FULL*2) == Gaussian(8)
    assert height(FULL) == Gaussian(4)
    assert linear(fold(FULL)) == linear(X*2)
    print("Fourth powers: 96 folded matrices, Q8, 9 Schreier generators, 4 translations and height 8")


if __name__ == "__main__":
    check()
