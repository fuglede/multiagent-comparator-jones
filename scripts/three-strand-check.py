#!/usr/bin/env python3
"""Exact checks for notes/three-strand-burau-trace.md (task three-strand-detection).

1. Formula (J): for every word on 3 strands, the challenge's jonesCoefficient (Statement.lean, A-exponents,
   t = A^-4) equals (-sqrt t)^e (t + t^-1 + tr Bur(beta)), with reduced Burau
   sigma1 -> [[-t, 1], [0, 1]], sigma2 -> [[1, 0], [t, -t]].  Checked on ALL words of length <= MAXLEN and on
   random longer words.  The state sum is reimplemented here (union-find for componentCount).
2. The ingredients of the proof: Bur(h) = t^3 I for h = (sigma1 sigma2)^3; the traces of Murasugi's families
   (2) and (3); the lemma tr(U L^{a_1} ... U L^{a_n}) >= 2 + n a_j at t = -1.
3. A bounded sanity scan: which Murasugi normal forms with |d| <= 3 and small exponents have V = 1.
   Expected: exactly sigma1 sigma2^-1, sigma1^-1 sigma2^-1 and h sigma1^-3 sigma2^-1.

Exact integer arithmetic; runs in well under a minute.  Usage: python3 scripts/three-strand-check.py [MAXLEN]
"""
import itertools, random, sys, time
from collections import defaultdict

T0 = time.time()
def say(*a): print("[%5.1fs]" % (time.time() - T0), *a, flush=True)

# ---- the challenge's state sum, on n + 1 strands (word letters (i, s), i in 0..n-1, s = +-1) ----
def component_count(n, rows):
    parent = {}
    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def union(a, b): parent[find(a)] = find(b)
    L = len(rows)
    for r in range(L + 1):
        for c in range(n + 1): find((r, c))
    for r, (i, routing) in enumerate(rows):
        for j in range(n + 1):
            if j not in (i, i + 1): union((r, j), (r + 1, j))
        if routing == "crossed": union((r, i), (r + 1, i + 1)); union((r, i + 1), (r + 1, i))
        elif routing == "vertical": union((r, i), (r + 1, i)); union((r, i + 1), (r + 1, i + 1))
        else: union((r, i), (r, i + 1)); union((r + 1, i), (r + 1, i + 1))
    for c in range(n + 1): union((L, c), (0, c))
    return len({find(x) for x in list(parent)})

def jones_coefficients(n, word):
    """dict e -> jonesCoefficient b e (nonzero entries only), as in Statement.lean."""
    w = sum(s for _, s in word); out = defaultdict(int)
    for choice in itertools.product((0, 1), repeat=len(word)):
        rows, ex = [], 0
        for (i, s), c in zip(word, choice):
            rows.append((i, "vertical" if c == 0 else "capCup")); ex += s if c == 0 else -s
        poly = {0: 1}
        for _ in range(component_count(n, rows) - 1):     # (-A^2 - A^-2)^m
            nxt = defaultdict(int)
            for k, v in poly.items(): nxt[k + 2] -= v; nxt[k - 2] -= v
            poly = nxt
        for k, v in poly.items(): out[k + ex - 3 * w] += v  # coefficient at e reads poly at e + 3w - ex
    sign = 1 if w % 2 == 0 else -1
    return {k: sign * v for k, v in out.items() if v}

def is_knot(n, word): return component_count(n, [(i, "crossed") for i, _ in word]) == 1

# ---- Laurent polynomials in t (dict exponent -> int) and 2x2 Burau matrices ----
def padd(*ps):
    o = defaultdict(int)
    for p in ps:
        for k, v in p.items(): o[k] += v
    return {k: v for k, v in o.items() if v}
def pmul(a, b):
    o = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items(): o[i + j] += x * y
    return {k: v for k, v in o.items() if v}
def mmul(P, Q): return [[padd(pmul(P[i][0], Q[0][j]), pmul(P[i][1], Q[1][j])) for j in range(2)] for i in range(2)]
BUR = {(0, 1): [[{1: -1}, {0: 1}], [{}, {0: 1}]], (1, 1): [[{0: 1}, {}], [{1: 1}, {1: -1}]],
       (0, -1): [[{-1: -1}, {-1: 1}], [{}, {0: 1}]], (1, -1): [[{0: 1}, {}], [{0: 1}, {-1: -1}]]}
def burau(word):
    M = [[{0: 1}, {}], [{}, {0: 1}]]
    for c in word: M = mmul(M, BUR[c])
    return M
def trace(word): M = burau(word); return padd(M[0][0], M[1][1])

def formula_A(word):
    """(-sqrt t)^e (t + 1/t + tr Bur) rewritten in A with t = A^-4: t^k -> A^(-4k), (-sqrt t)^e -> (-1)^e A^(-2e)."""
    e = sum(s for _, s in word)
    inner = padd({1: 1, -1: 1}, trace(word))
    return {-4 * k - 2 * e: v * (-1) ** e for k, v in inner.items()}

def fmt(p): return " + ".join("%d t^%d" % (v, k) for k, v in sorted(p.items())) or "0"

S1, S2, s1, s2 = (0, 1), (1, 1), (0, -1), (1, -1)
H = [S1, S2] * 3
def murasugi(d, family, p):
    hd = (H if d >= 0 else [s2, s1] * 3) * abs(d)
    if family == 1: w = [c for a in p for c in [S1] + [s2] * a]
    elif family == 2: w = [S2 if p > 0 else s2] * abs(p)
    else: w = [s1] * (-p) + [s2]
    return hd + w

def main():
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    letters = [S1, S2, s1, s2]
    total = sum(4 ** L for L in range(maxlen + 1))
    say("1. formula (J) on all %d words of length <= %d" % (total, maxlen))
    bad = 0; knots = 0; v1 = []
    for L in range(maxlen + 1):
        for word in itertools.product(letters, repeat=L):
            J = jones_coefficients(2, list(word))
            if J != formula_A(list(word)): bad += 1
            if J == {0: 1}: v1.append(word)
            knots += is_knot(2, list(word))
        say("   length %d done: mismatches so far %d" % (L, bad))
    rng = random.Random(20261205)
    for _ in range(200):
        word = [rng.choice(letters) for _ in range(rng.randint(maxlen + 1, 14))]
        if jones_coefficients(2, word) != formula_A(word): bad += 1
    say("   plus 200 random words of length %d..14: total mismatches %d" % (maxlen + 1, bad))
    say("   words of length <= %d with V = 1: %d, all knots: %s" % (maxlen, len(v1), all(is_knot(2, list(w)) for w in v1)))

    say("2. ingredients")
    say("   Bur(h) =", burau(H), "(t^3 I expected)")
    for m in (-1, -2, -3): say("   tr Bur(sigma1^%d sigma2^-1) = %s" % (m, fmt(trace(murasugi(0, 3, m)))))
    for m in range(-3, 4): say("   tr Bur(sigma2^%d) = %s" % (m, fmt(trace(murasugi(0, 2, m)) if m else {0: 2})))
    say("   tr Bur(sigma1 sigma2^-1) = %s" % fmt(trace(murasugi(0, 1, (1,)))))
    ok = True
    for n in range(1, 5):
        for a in itertools.product(range(4), repeat=n):
            if not any(a): continue
            M = [[1, 0], [0, 1]]
            for ai in a:
                for X in ([[1, 1], [0, 1]], [[1, 0], [ai, 1]]): M = [[sum(M[i][k] * X[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            T = M[0][0] + M[1][1]
            tm1 = trace(murasugi(0, 1, a)); Tt = sum(v * (-1) ** k for k, v in tm1.items())
            ok &= (T == Tt) and T >= 2 + n * max(a) and (T == 3) == (a == (1,))
    say("   lemma T = tr Bur(w)(t=-1) >= 2 + n max a_j, T = 3 only for w = sigma1 sigma2^-1 (n <= 4, a_i <= 3):", ok)

    say("3. Murasugi normal forms with |d| <= 3 and V = 1")
    hits = []
    for d in range(-3, 4):
        for p in (-1, -2, -3):
            if formula_A(murasugi(d, 3, p)) == {0: 1}: hits.append(("(3)", d, p))
        for p in range(-8, 9):
            if formula_A(murasugi(d, 2, p)) == {0: 1}: hits.append(("(2)", d, p))
        for n in range(1, 4):
            for a in itertools.product(range(4), repeat=n):
                if any(a) and formula_A(murasugi(d, 1, a)) == {0: 1}: hits.append(("(1)", d, a))
    say("   hits (family, d, exponents):", hits)
    for fam, d, p in hits:
        w = murasugi(d, {"(1)": 1, "(2)": 2, "(3)": 3}[fam], p)
        say("   %s d=%d %s: state sum gives V = 1: %s, knot: %s" % (fam, d, p, jones_coefficients(2, w) == {0: 1}, is_knot(2, w)))

if __name__ == "__main__":
    main()
