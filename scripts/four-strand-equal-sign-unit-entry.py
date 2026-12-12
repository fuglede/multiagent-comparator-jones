"""Finite residue checks for the monomial-piece argument.

For Z^m B with m = 0 or 2, the trace and upper right entry determine the
other matrix up to lower-shear conjugacy and a single modular residue.
"""
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-equal-sign-interior.py")))
Z, WRITHES, sign, correction, defect = (lib[key] for key in
                                        ("Z", "WRITHES", "sign", "correction", "defect"))
power, equal = (lib["shared"][key] for key in ("power", "equal"))


def seeds():
    """Representatives grouped by effective writhe."""
    yield -5, power(Z, -2)+"B"+"a"*10+"BBA"
    yield -3, power(Z, -2)+"B"+"a"*12+"BBA"
    yield -1, "BaaBBaBA"
    yield -1, "BaBaBaBA"
    yield 1, "BaaaBA"
    yield 3, Z+"BBBA"
    yield 13, Z*3+"BaBaBBBBBaBA"
    yield 13, Z*3+"BaBBBBaBBaBA"
    for w, v in ((17, 14), (19, 12)):
        yield w, Z*5+"Baa"+"B"*v+"aBA"
        yield w, Z*5+"Ba"+"B"*(v-1)+"aBaBA"


def matrix(word):
    a, b, q, d = 1, 0, 0, 1
    for letter in word:
        s = 1 if letter.islower() else -1
        if letter.lower() == "a":
            b, d = b+s*a, d+s*q
        else:
            assert letter.lower() == "b"
            a, q = a-s*b, q-s*d
    return a, b, q, d


def check_seeds():
    for original in WRITHES:
        for w, delta in ((original, correction(original)), (14-original, -correction(original))):
            trace = 4-w-delta//2
            b = (6-3*trace-sign(w))//2
            assert b and 2*b == 6-3*trace-sign(w)
            allowed = {a for a in range(abs(b)) if (a*(trace-a)-1) % b == 0}
            covered = set()
            for row, h in seeds():
                if row != w:
                    continue
                a, upper, _, d = matrix(h)
                assert a+d == trace and upper == b
                assert sum(1 if l.islower() else -1 for l in h) == w-1
                covered.add(a % abs(b))
                values = []
                for n in (-1, 0, 1):
                    h1 = power("B", n)+h+power("b", n)
                    if w > 5:
                        assert b > 0
                        h1 = "AAA"+Z+h1.swapcase()+"AAA"
                        g = Z*2+"B"
                    else:
                        g = "B"
                    values.append(defect(g+"c"+h1+"c", original))
                assert values[0] == values[1] == values[2]
                if not values[0]:
                    assert w in (-1, 1, 3)
                    for n in (-1, 0):
                        short = "B"+"c"+power("B", n)+h+power("b", n)+"c"
                        if w == 3:
                            reduced = "Bc"+"aabaa"+"B"*(2+n)+"A"+power("b", n)+"c"
                        else:
                            reduced = lib["shared"]["cancel"](short)
                        equal(short, reduced)
                        assert len(reduced) <= 11
            assert covered == allowed
            print(f"w = {w}, {len(covered)} residues")


def check_two_units():
    survivors = set()
    for s in (-1, 1):
        for w in WRITHES:
            target = (1+4*s)**2-2*sign(w)
            for x in range(-target, target+1):
                if not x or target % x or x > target//x:
                    continue
                i, k = (x-5)//2, (target//x-5)//2
                p, rem = divmod(w-i-k, 6)
                if rem or p % 2:
                    continue
                if correction(w) == (1+s)**2*(3*p+1-w):
                    survivors.add((s, w, p, i, k))
    assert survivors == {(-1, -1, 0, -2, 1), (-1, 1, 2, -8, -3),
                         (-1, 1, 0, -2, 3), (-1, 3, 2, -6, -3),
                         (1, -5, -2, -2, 9), (1, -3, -2, -2, 11),
                         (1, 1, 0, -1, 2)}
    for m, i, k in ((1, -2, 3), (0, -1, 2)):
        word = power(Z, m)+"B"+power("a", i)+"c"+power(Z, -m)+"B"+power("a", k)+"c"
        assert not defect(word, 1)


if __name__ == "__main__":
    check_seeds()
    check_two_units()
