#!/usr/bin/env python3
"""Check the cable and torus-knot curvature claims in notes/jones-cable-curvature.md.

Standard library only.  Run as  python3 -S scripts/jones-cable-curvature.py
All curvatures are kappa = [theta^2] |V(-e^{-i theta})|^2, computed exactly.

1. kappa(T(p,q)) = (p^2-1)(q^2-1)/4 for odd coprime p, q.
2. The cabling formula V_C = t^{-q} (t+t^{-1}) J_4 - t^{-2q} V, with J_4 from
   Morton's formula, reproduces the Temperley-Lieb value kappa(C_{3,31}(T(3,5))) = 2352,
   and kappa(C_{3,q}(T(a,b))) = 48 L for all a < 24, b < 36, |q| < 30.
3. Symbolic identity: for odd a, b, J_4 - V = -(a^2-1)(b^2-1)/2 x^2 + O(x^3) at q = -e^x,
   proved as an identity of polynomials in (a, b), one residue class mod 8 at a time.
4. A 24-crossing determinant-one knot with kappa = -288.
"""
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import product
from math import gcd


# ---------- Laurent polynomials: dict exponent -> int ----------
def ladd(a, b, c=1):
    r = defaultdict(int, a)
    for k, v in b.items():
        r[k] += c*v
    return {k: v for k, v in r.items() if v}


def lmul(a, b):
    r = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            r[i+j] += x*y
    return {k: v for k, v in r.items() if v}


def ldiv(a, b):
    """Exact division of Laurent polynomials."""
    a = dict(a)
    q = {}
    bt = max(b)
    while a:
        at = max(a)
        c, rem = divmod(a[at], b[bt])
        assert rem == 0
        q[at-bt] = c
        a = ladd(a, {k+at-bt: v*c for k, v in b.items()}, -1)
    return q


def kappa_from(V, unit):
    """V: Laurent polynomial in a root u with t = u^unit (exponents all congruent mod unit).
    Returns (V(-1) up to sign, kappa)."""
    r = next(iter(V)) % unit
    assert all(k % unit == r for k in V)
    W = {(k-r)//unit: v for k, v in V.items()}
    s0 = sum((-1)**j*c for j, c in W.items())
    s1 = sum((-1)**j*j*c for j, c in W.items())
    s2 = sum((-1)**j*j*j*c for j, c in W.items())
    return s0, s1*s1-s0*s2


# ---------- 1. torus knots ----------
def torus_jones(p, q):
    num = {0: 1, p+1: -1, q+1: -1, p+q: 1}
    out = {}
    while num:
        k = min(num)
        c = num[k]
        out[k] = c
        num = ladd(num, {k: c, k+2: -c}, -1)
    s = (p-1)*(q-1)//2
    return {k+s: v for k, v in out.items()}


for p in range(3, 16, 2):
    for q in range(p+2, 40, 2):
        if gcd(p, q) == 1:
            d, k = kappa_from(torus_jones(p, q), 1)
            assert abs(d) == 1 and k == (p*p-1)*(q*q-1)//4
print("1. kappa(T(p,q)) = (p^2-1)(q^2-1)/4 for odd coprime p < q < 40, p < 16")


# ---------- 2. Morton / Rosso-Jones cables of torus knots (exponents in q^(1/4)) ----------
def br(n):
    return {2*n: 1, -2*n: -1} if n else {}


def morton(a, b, N):
    """J_N^unnormalised(T(a,b)) * {1}, exponents in quarter powers of q."""
    tot = {}
    for tk in range(-(N-1), N, 2):
        e = a*b*tk*tk + 2*b*tk
        tot = ladd(tot, lmul({e: 1}, br(a*tk+1)))
    return lmul({-a*b*(N*N-1): 1}, tot)


def cable(a, b, q):
    j4bar = ldiv(morton(a, b, 4), br(2))
    v = ldiv(morton(a, b, 2), br(2))
    return ladd(lmul({-4*q: 1}, j4bar), lmul({-8*q: 1}, v), -1)


assert kappa_from(cable(3, 5, 31), 4)[1] == 2352
count = 0
for a in range(3, 24, 2):
    for b in range(a+2, 36, 2):
        if gcd(a, b) > 1:
            continue
        for q in range(-29, 30, 2):
            if q % 3 == 0:
                continue
            d, k = kappa_from(cable(a, b, q), 4)
            L = 3*(a*a-1)*(b*b-1)//576 + (q*q-1)//24 + (a*a-1)*(b*b-1)//24
            assert abs(d) == 1 and k == 48*L, (a, b, q, k, 48*L)
            count += 1
print(f"2. kappa(C_3,q(T(a,b))) = 48L in {count} cases; C_3,31(T(3,5)) gives 2352")


# ---------- 3. symbolic identity for all torus knots ----------
K = 4


def padd(p, r, c=1):
    s = defaultdict(Fr, p)
    for k, v in r.items():
        s[k] += c*v
    return {k: v for k, v in s.items() if v}


def pmul(p, r):
    s = defaultdict(Fr)
    for (i, j), x in p.items():
        for (k, l), y in r.items():
            s[(i+k, j+l)] += x*y
    return {k: v for k, v in s.items() if v}


def ppow(p, n):
    r = {(0, 0): Fr(1)}
    for _ in range(n):
        r = pmul(r, p)
    return r


def cadd(x, y, c=1):
    r = {}
    for k in range(4):
        p = padd(x.get(k, {}), y.get(k, {}), c)
        if p:
            r[k] = p
    return r


def cmul(x, y):
    r = {}
    for i, p in x.items():
        for j, q in y.items():
            e, s = i+j, 1
            if e >= 4:
                e, s = e-4, -1
            r[e] = padd(r.get(e, {}), pmul(p, q), s)
            if not r[e]:
                del r[e]
    return r


def sadd(s, t, c=1):
    return [cadd(s[i], t[i], c) for i in range(K+1)]


def smul(s, t):
    r = [{} for _ in range(K+1)]
    for i in range(K+1):
        for j in range(K+1-i):
            if s[i] and t[j]:
                r[i+j] = cadd(r[i+j], cmul(s[i], t[j]))
    return r


def qpow(e, ra, rb):
    """q^{e/4} with q = -e^x and q^{1/4} = w e^{x/4}, w = e^{i pi/4}."""
    m = int(sum(v*ra**i*rb**j for (i, j), v in e.items())) % 8
    s = 1
    if m >= 4:
        m, s = m-4, -1
    out, fact = [], 1
    for n in range(K+1):
        fact *= max(n, 1)
        out.append({m: {k: v*Fr(s, fact*4**n) for k, v in ppow(e, n).items()}})
    return out


def lin(*terms):
    p = {}
    for c, mon in terms:
        p = padd(p, {mon: Fr(c)})
    return p


def normalized(N, ra, rb):
    num = [{} for _ in range(K+1)]
    for tk in range(-(N-1), N, 2):
        for sg in (1, -1):
            e = lin((tk*tk-(N*N-1), (1, 1)), (2*tk, (0, 1)), (2*sg*tk, (1, 0)), (2*sg, (0, 0)))
            num = sadd(num, qpow(e, ra, rb), sg)
    den = sadd(qpow(lin((2*N, (0, 0))), ra, rb), qpow(lin((-2*N, (0, 0))), ra, rb), -1)
    assert not num[0] and not den[0]
    num, den = num[1:]+[{}], den[1:]+[{}]
    (k0, p0), = den[0].items()
    c = p0[(0, 0)]
    inv0 = {(4-k0) % 4: {(0, 0): (-1 if k0 else 1)/c}}
    assert cmul(den[0], inv0) == {0: {(0, 0): Fr(1)}}
    y = smul([inv0]+[{}]*K, den)
    y[0] = {}
    r = [{0: {(0, 0): Fr(1)}}]+[{}]*K
    term = list(r)
    for i in range(K):
        term = smul(term, y)
        r = sadd(r, term, -1 if i % 2 == 0 else 1)
    return smul(num, smul(r, [inv0]+[{}]*K))


target = {k: -v/2 for k, v in pmul(lin((1, (2, 0)), (-1, (0, 0))), lin((1, (0, 2)), (-1, (0, 0)))).items()}
for ra, rb in product((1, 3, 5, 7), repeat=2):
    d = sadd(normalized(4, ra, rb), normalized(2, ra, rb), -1)
    assert not d[0] and not d[1] and d[2] == {0: target}
print("3. J_4 - V = -(a^2-1)(b^2-1)/2 x^2 + O(x^3) for all odd a, b (16 residue classes)")


# ---------- 4. a determinant-one knot with kappa = -288 ----------
DELTA = {2: -1, -2: -1}          # loop value -A^2 - A^-2, exponents in A


def tl3_closure(word):
    """Normalized bracket of a 3-braid closure.  word: list of ('s', g) or ('e', g)."""
    n = 3
    ident = tuple([n+j for j in range(n)]+list(range(n)))
    vec = {ident: {0: 1}}

    def times_e(d, i):
        m = list(d)
        a_, b_ = m[n+i], m[n+i+1]
        if a_ == n+i+1:
            return d, True
        m[a_], m[b_] = b_, a_
        m[n+i], m[n+i+1] = n+i+1, n+i
        return tuple(m), False
    for kind, g in word:
        i = abs(g)-1
        new = {}
        for d, c in vec.items():
            e, loop = times_e(d, i)
            ce = lmul(c, DELTA) if loop else c
            if kind == 'e':
                new[e] = ladd(new.get(e, {}), ce)
                continue
            a1, a2 = ({1: 1}, {-1: 1}) if g > 0 else ({-1: 1}, {1: 1})
            new[d] = ladd(new.get(d, {}), lmul(c, a1))
            new[e] = ladd(new.get(e, {}), lmul(ce, a2))
        vec = {d: c for d, c in new.items() if c}
    tot = {}
    for d, c in vec.items():   # close strands 1, 2; strand 0 stays open
        seen, loops = set(), 0
        for s in range(2*n):
            if s in seen:
                continue
            stack, op = [s], False
            seen.add(s)
            while stack:
                x = stack.pop()
                nb = [d[x]]
                j = x if x < n else x-n
                if j >= 1:
                    nb.append(x+n if x < n else x-n)
                else:
                    op = True
                for y in nb:
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
            loops += not op
        f = {0: 1}
        for _ in range(loops):
            f = lmul(f, DELTA)
        tot = ladd(tot, lmul(c, f))
    return tot


def tsum(x, y):
    (a1, b1), (a2, b2) = x, y
    return (lmul(a1, a2), ladd(ladd(lmul(a1, b2), lmul(b1, a2)), lmul(lmul(b1, b2), DELTA)))


def rot(x):
    return (x[1], x[0])


def twist(k):
    t = ({0: 1}, {})
    for _ in range(abs(k)):
        t = tsum(t, ({1: 1}, {-1: 1}) if k > 0 else ({-1: 1}, {1: 1}))
    return t


def numer(x):
    return ladd(lmul(x[0], DELTA), x[1])


braid = [('s', g) for g in [1, 2]*7]          # T(3,7)
u = tl3_closure(braid[1:])                     # first crossing replaced by the identity
v = tl3_closure([('e', 1)]+braid[1:])          # ... and by e_1
dm1 = ladd(lmul(DELTA, DELTA), {0: 1}, -1)
X = (ldiv(ladd(lmul(DELTA, u), v, -1), dm1), ldiv(ladd(lmul(DELTA, v), u, -1), dm1))
Ytref = tsum(rot(twist(-2)), rot(twist(3)))    # trefoil tangle
Y = rot(tsum(rot(Ytref), twist(6)))
knot = numer(tsum(X, Y))
d, k = kappa_from(knot, 4)
assert abs(d) == 1 and k == -288
caps = [numer(tsum(X, rot(twist(0)))), numer(tsum(twist(0), Y))]
assert all(abs(kappa_from(c, 4)[0]) == 1 and kappa_from(c, 4)[1] == 0 for c in caps)
print("4. X + S T^6 S(trefoil tangle): determinant one, kappa = -288 (24 crossings); both caps have kappa 0")
