"""Generate and pre-check the TL_5 block data for Proofs/FiveStrandBlocks.lean (task five-strand-trace-formula).

Reads the 42 verified boundary-matching states of Proofs/MatchingTable5.lean (partners over endpoints
0..4 top, 5..9 bottom; caps[i] = (loop, target) for appending e_i at the bottom).  For the standard
modules V3 (link states with 3 defects, dim 4) and V1 (1 defect, dim 5) it computes the monomial action
rho_k(m) e_j = d^a e_j' (or 0), attaching the link state to the bottom of the diagram m.  It checks, before
any Lean is written:
  (I) rho_k(identity) = id;
  (A) rho_k(m) rho_k(e_i) = d^loop(m,i) rho_k(m e_i) for all 42 states and i, where e_i = step(identity, i);
  (C) d^closes(m) = U5(d) [m = identity] + U3(d) tr rho_3(m) + U1(d) tr rho_1(m) as polynomials in d.
Then it prints the Lean literal arrays.  Usage: python3 scripts/five-strand-block-data.py [--lean]
"""
import re, sys, itertools

N = 5
src = open("Proofs/MatchingTable5.lean").read()
rows = re.findall(r"⟨\[([0-9, ]+)\], #\[([^\]]*)\], (\d+)⟩", src)
table = []
for partners, caps, circles in rows:
    p = [int(x) for x in partners.split(",")]
    c = [(t == "true", int(k)) for t, k in re.findall(r"\((true|false), (\d+)\)", caps)]
    table.append((p, c, int(circles)))
assert len(table) == 42

def link_states(k):
    out = []
    for p in itertools.product(range(-1, N), repeat=N):
        if any(p[j] == j or (p[j] >= 0 and p[p[j]] != j) for j in range(N)): continue
        if sum(1 for x in p if x == -1) != k: continue
        arcs = [(j, p[j]) for j in range(N) if p[j] > j]
        if any(a < c < b < e for (a, b) in arcs for (c, e) in arcs): continue
        if any(a < t < b and p[t] == -1 for (a, b) in arcs for t in range(N)): continue
        out.append(p)
    return sorted(out, key=lambda p: [(x if x >= 0 else 9) for x in p])

def act(m, ell, k):
    """Diagram m (partners over 10 endpoints) with link state ell glued to its bottom.
    Returns (loops, new link state) or None if defects are lost."""
    partners = table[m][0]
    # graph on vertices: top t (0..4), bottom b (5..9); ell joins bottoms 5+j with 5+ell[j], or marks defect
    adj = {v: [] for v in range(10)}
    for v in range(10): adj[v].append(partners[v])
    for j in range(N):
        if ell[j] >= 0: adj[5 + j].append(5 + ell[j])
    seen = set(); loops = 0; new = [None] * N
    for v in range(10):
        if v in seen: continue
        comp = []; stack = [v]
        while stack:
            x = stack.pop()
            if x in seen: continue
            seen.add(x); comp.append(x); stack.extend(adj[x])
        tops = sorted(x for x in comp if x < 5)
        defects = [x for x in comp if x >= 5 and ell[x - 5] == -1]
        if not tops and not defects: loops += 1
        elif len(tops) == 2 and not defects: new[tops[0]] = tops[1]; new[tops[1]] = tops[0]
        elif len(tops) == 1 and len(defects) == 1: new[tops[0]] = -1
        else: return None   # two defects joined, or a top point paired with nothing valid
    if sum(1 for x in new if x == -1) != k: return None
    return loops, tuple(new)

def rho(k):
    S = link_states(k); idx = {s: n for n, s in enumerate(S)}
    R = []
    for m in range(42):
        row = []
        for s in S:
            r = act(m, s, k)
            row.append(None if r is None else (r[0], idx[r[1]]))
        R.append(row)
    return S, R

def compose(R, m1, m2, j):  # rho(m1) rho(m2) e_j
    a = R[m2][j]
    if a is None: return None
    b = R[m1][a[1]]
    if b is None: return None
    return (a[0] + b[0], b[1])

def poly_U(n):  # Chebyshev U_n(d) as coefficient list
    a, b = [1], [0, 1]
    if n == 0: return a
    for _ in range(n - 1):
        c = [0] + b
        c = [x - (a[i] if i < len(a) else 0) for i, x in enumerate(c)]
        a, b = b, c
    return b

def padd(p, q): return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]
def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
def strip(p):
    while p and p[-1] == 0: p = p[:-1]
    return p

def main():
    lean = "--lean" in sys.argv
    ident = 0
    assert table[ident][0] == [5, 6, 7, 8, 9, 0, 1, 2, 3, 4]
    caps = [table[ident][1][i][1] for i in range(4)]   # state index of e_i
    assert all(not table[ident][1][i][0] for i in range(4))
    ok = True
    blocks = {}
    for k in (3, 1):
        S, R = rho(k); blocks[k] = (S, R)
        D = len(S)
        if any(R[ident][j] != (0, j) for j in range(D)): print("identity check FAILED", k); ok = False
        for m in range(42):
            for i in range(4):
                loop, target = table[m][1][i]
                for j in range(D):
                    lhs = compose(R, m, caps[i], j)
                    r = R[target][j]
                    rhs = None if r is None else (r[0] + int(loop), r[1])
                    if lhs != rhs: print("hom check FAILED", k, m, i, j, lhs, rhs); ok = False
    S3, R3 = blocks[3]; S1, R1 = blocks[1]
    for m in range(42):
        lhs = [0] * table[m][2] + [1]
        rhs = poly_U(5) if m == ident else [0]
        for k, R, D in ((3, R3, 4), (1, R1, 5)):
            tr = [0]
            for j in range(D):
                if R[m][j] is not None and R[m][j][1] == j: tr = padd(tr, [0] * R[m][j][0] + [1])
            rhs = padd(rhs, pmul(poly_U(k), tr))
        if strip(lhs) != strip(rhs): print("base check FAILED", m, lhs, rhs); ok = False
    print("dims", len(S3), len(S1), "| link states V3:", S3, "| V1:", S1)
    print("ALL CHECKS PASS" if ok else "SOME CHECKS FAILED", flush=True)
    if lean:
        for name, R in (("block3", R3), ("block1", R1)):
            print("private def %s : Array (Array (Option (Nat × Nat))) := #[" % name)
            for m in range(42):
                cells = ", ".join("none" if c is None else "some (%d, %d)" % c for c in R[m])
                print("    #[%s]%s" % (cells, "," if m < 41 else ""))
            print("  ]")

if __name__ == "__main__":
    main()
