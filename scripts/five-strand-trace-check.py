"""Numerical check of the five-strand Jones trace formula (task five-strand-trace-formula).

For a word w on 5 strands (generators 0..3, signs +-1), compares the bracket state sum of the
closure, in the challenge's convention (crossing = A^s [vertical + A^(-2s) capcup], one factor
delta per circle), with the Markov-trace decomposition

    sum over states of delta^circles  =  U5(d) Tr_V5 + U3(d) Tr_V3 + U1(d) Tr_V1

where V_k is the TL_5 standard module with k through strands (dims 1, 4, 5) and the generator
acts as 1 + A^(-2s) e_i (the vertical factor A^s is pulled out).  It also checks that Tr_V3
equals the trace of the reduced Burau matrix at t = A^-4, up to the diagonal change of basis,
and prints the 5-dimensional block traces.  Exact over Q (Fractions) at several rational A.

Usage: python3 scripts/five-strand-trace-check.py [MAXLEN] [RANDOM]
Prints one line per length and a summary; flushes as it goes.
"""
import itertools, random, sys, time
from fractions import Fraction as F

T0 = time.time()
def say(*a): print("[%6.1fs]" % (time.time() - T0), *a, flush=True)
N = 5

# ---------- state sum: count circles of the closed smoothing ----------
def circles(word, choice):
    """word: list of (i, s); choice: list of bools (True = cap-cup).  Closure of a 5-strand diagram."""
    parent = {}
    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def union(a, b): parent[find(a)] = find(b)
    L = len(word)
    # vertex (r, j): strand j at height r (0..L); closure joins (0, j) with (L, j)
    for r, ((i, s), cc) in enumerate(zip(word, choice)):
        for j in range(N):
            if j in (i, i + 1) and cc: continue
            union((r, j), (r + 1, j))
        if cc:
            union((r, i), (r, i + 1)); union((r + 1, i), (r + 1, i + 1))
    for j in range(N): union((0, j), (L, j))
    return len({find((r, j)) for r in range(L + 1) for j in range(N)})

def state_sum(word, A):
    d = -A ** 2 - A ** -2
    tot = F(0)
    for choice in itertools.product([False, True], repeat=len(word)):
        wgt = F(1)
        for (i, s), cc in zip(word, choice):
            if cc: wgt *= A ** (-2 * s)
        tot += wgt * d ** circles(word, choice)
    return tot

# ---------- TL_5 standard modules on link states ----------
def link_states(k):
    # simpler exhaustive generation with checks
    out = []
    for p in itertools.product(range(-1, N), repeat=N):
        ok = True
        for j in range(N):
            if p[j] == j: ok = False; break
            if p[j] >= 0 and p[p[j]] != j: ok = False; break
        if not ok: continue
        if sum(1 for x in p if x == -1) != k: continue
        arcs = [(j, p[j]) for j in range(N) if p[j] > j]
        if any(a < c < b < e for (a, b) in arcs for (c, e) in arcs): continue
        if any(a < t < b and p[t] == -1 for (a, b) in arcs for t in range(N)): continue
        out.append(p)
    return sorted(out)

def act_e(i, p, d):
    """e_i acting on link state p: returns (coefficient, new state) or None (zero)."""
    a, b = p[i], p[i + 1]
    if a == i + 1: return d, p
    q = list(p)
    if a == -1 and b == -1: return None
    if a == -1:   # i defect, i+1 paired with b: defect moves to b
        q[i] = i + 1; q[i + 1] = i; q[b] = -1; return 1, tuple(q)
    if b == -1:
        q[i] = i + 1; q[i + 1] = i; q[a] = -1; return 1, tuple(q)
    q[i] = i + 1; q[i + 1] = i; q[a] = b; q[b] = a; return 1, tuple(q)

def block_trace(word, A, k):
    d = -A ** 2 - A ** -2
    S = link_states(k); idx = {p: n for n, p in enumerate(S)}
    dim = len(S)
    M = [[F(int(r == c)) for c in range(dim)] for r in range(dim)]
    for (i, s) in word:   # right-multiply generator matrices in word order
        G = [[F(int(r == c)) for c in range(dim)] for r in range(dim)]
        for c, p in enumerate(S):
            res = act_e(i, p, d)
            if res is not None:
                coef, q = res
                G[idx[q]][c] += A ** (-2 * s) * coef
        M = [[sum(M[r][t] * G[t][c] for t in range(dim)) for c in range(dim)] for r in range(dim)]
    return sum(M[r][r] for r in range(dim)), dim

def U(k, d):
    a, b = F(1), d
    if k == 0: return a
    for _ in range(k - 1): a, b = b, d * b - a
    return b

def reduced_burau_trace(word, t):
    """Reduced Burau of B_5 (4x4), standard matrices; sigma_i^-1 uses the inverse."""
    n = N - 1
    def gen(i):
        M = [[F(int(r == c)) for c in range(n)] for r in range(n)]
        M[i][i] = -t
        if i > 0: M[i][i - 1] = t
        if i < n - 1: M[i][i + 1] = F(1)
        return M
    def inv(M):
        m = len(M); A_ = [row[:] + [F(int(r == c)) for c in range(m)] for r, row in enumerate(M)]
        for c in range(m):
            piv = next(r for r in range(c, m) if A_[r][c] != 0); A_[c], A_[piv] = A_[piv], A_[c]
            pv = A_[c][c]; A_[c] = [x / pv for x in A_[c]]
            for r in range(m):
                if r != c and A_[r][c] != 0:
                    f = A_[r][c]; A_[r] = [x - f * y for x, y in zip(A_[r], A_[c])]
        return [row[m:] for row in A_]
    M = [[F(int(r == c)) for c in range(n)] for r in range(n)]
    for (i, s) in word:
        G = gen(i) if s == 1 else inv(gen(i))
        M = [[sum(M[r][q] * G[q][c] for q in range(n)) for c in range(n)] for r in range(n)]
    return sum(M[r][r] for r in range(n))

def main():
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    nrand = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    say("dims of standard modules (5,3,1 defects):", [len(link_states(k)) for k in (5, 3, 1)])
    As = [F(2), F(3, 2), F(-5, 3)]
    gens = [(i, s) for i in range(N - 1) for s in (1, -1)]
    words = []
    for L in range(maxlen + 1): words += [list(w) for w in itertools.product(gens, repeat=L)]
    rng = random.Random(1)
    for _ in range(nrand): words.append([rng.choice(gens) for _ in range(rng.randint(5, 9))])
    bad = 0; burau_bad = 0; ratios = set(); checked = 0
    for n, w in enumerate(words):
        for A in As:
            d = -A ** 2 - A ** -2
            lhs = state_sum(w, A)
            T5, _ = block_trace(w, A, 5); T3, _ = block_trace(w, A, 3); T1, _ = block_trace(w, A, 1)
            rhs = U(5, d) * T5 + U(3, d) * T3 + U(1, d) * T1
            if lhs != rhs: bad += 1; say("MISMATCH", w, A, lhs, rhs)
            # the 4-dim block should equal the reduced Burau trace at t = A^-4 ("tr", no scaling)
            wr = sum(s for _, s in w)
            tb = reduced_burau_trace(w, A ** -4)
            # generator 1 + A^-2s e_i vs Burau: compare T3 with  A^(-2 wr) * tb  and other scalings
            cands = {"tr": tb, "A^-2w*tr": A ** (-2 * wr) * tb, "A^2w*tr": A ** (2 * wr) * tb, "(-A^-2)^w*tr": (-A ** -2) ** wr * tb, "(-A^2)^w*tr": (-A ** 2) ** wr * tb}
            hit = [k for k, v in cands.items() if v == T3]
            ratios.add(tuple(hit))
            if not hit: burau_bad += 1
            checked += 1
        if n % 500 == 0: say("checked %d/%d words (%d evaluations), mismatches %d" % (n + 1, len(words), checked, bad))
    say("DONE: %d evaluations, trace-formula mismatches %d, Burau identification failures %d, matching scalings %s"
        % (checked, bad, burau_bad, sorted(ratios)))

if __name__ == "__main__":
    main()
