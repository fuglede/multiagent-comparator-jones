"""Exact integer and Laurent checks for the exterior interval proof."""
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-equal-sign-interior.py")))
Z, power = lib["Z"], lib["shared"]["power"]


def parameters():
    for w in lib["WRITHES"]:
        yield w, lib["sign"](w), lib["correction"](w)
        yield 14-w, lib["sign"](w), -lib["correction"](w)


def defect(g, h, i, k, w):
    if w > 5:
        g, h = ("a"+Z+v.swapcase()+"a" for v in (g, h))
        i, k, w = -3-i, -3-k, 14-w
    return lib["defect"](g+power("a", i)+"c"+h+power("a", k)+"c", w)


def matrix(word):
    a, b, q, d = 1, 0, 0, 1
    for letter in word:
        if letter == "a":
            b, d = b+a, d+q
        else:
            assert letter == "B"
            a, q = a+b, q+d
    return a, b, q, d


def alternating(a, q):
    if a == 1:
        return "B"*q
    i, r = divmod(q, a)
    v, a = divmod(a, r)
    if a == 0:
        return "B"*i+"a"*(v-1)+"B"
    return "B"*i+"a"*v+alternating(a, r)


def power_rows():
    for w, sigma, delta in parameters():
        for q in range(3, 34, 2):
            if delta % (q+1):
                continue
            for s in (-1, 1):
                t = s*(3-w-q-delta//(q+1))
                H, rem = divmod((q+2)*t+sigma*s, 2*q)
                if rem or H < 1:
                    continue
                for a in range(H):
                    if (a*(a-t-2*s)+1) % H:
                        continue
                    A = H+a
                    while A-t-2*s < H:
                        A += H
                    F = A-t-2*s
                    Q = (A*F+1)//H
                    assert 0 < A < Q and 0 < F < Q
                    h = alternating(A, Q)
                    assert matrix(h) == (A, A-H, Q, Q-F)
                    m, rem = divmod(w+q-1-h.count("a")+h.count("B"), 6)
                    if rem or (-1)**(m % 2) != s:
                        continue
                    yield q, w, H, A, F, m, h


def check_powers():
    good, bad = set(), set()
    for q, w, H, A, F, m, h in power_rows():
        row = q, w, H, A, F, m
        values = [defect("B"*q, power(Z, m)+"B"*n+h+"b"+"a"*n+"B", 0, -1, w)
                  for n in range(3)]
        assert values[0] == values[1] == values[2]
        if values[0]:
            bad.add(row)
        else:
            good.add(row)
            assert h == ("BaaaB" if w == -1 else "BBB")
    assert good == {(3, -1, 1, 4, 1, 0), (3, 1, 1, 1, 2, 1)}
    assert bad == {(31, 19, 25, 78, 33, 9), (31, 19, 25, 92, 47, 9),
                   (7, 13, 11, 29, 14, 3), (7, 13, 11, 30, 15, 3)}
    print("Six power families, four with constant nonzero defect")


if __name__ == "__main__":
    check_powers()
