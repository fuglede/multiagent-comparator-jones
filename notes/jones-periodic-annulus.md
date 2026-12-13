# An annular obstruction for periodic knots

Let \(D\) be a knot diagram in an annulus and \(D_r\) its full
preimage in the connected \(r\)-fold cyclic cover of the annulus.
Ordinary closure means filling the central hole in the projection
plane. This describes rotation about a disjoint axis, allowing
arcs to run **both ways** around that axis. Let \(\lambda\) be
the absolute winding number of \(D\), i.e. the absolute linking
number with the axis. The lift \(D_n\) is a knot iff
\(\gcd(n,\lambda)=1\), by the monodromy of the cover. In that case
each \(D_r\) for \(r\mid n\) is also a knot of winding \(\lambda\).

**Theorem (paper proof).** Suppose \(n>1\) and \(D_n\) is a knot
with Jones polynomial one. Then \(\lambda\) is odd. For every
prime power \(d=p^a\mid n,\ a\ge1\),
\[
                 \lambda\equiv 1\ \text{or}\ -1\pmod{2pd}.          \tag{1}
\]
The sign can depend on the prime. In fact if \(p^{a+b-1}\mid n\)
with \(b\ge1\), the Jones polynomial of the quotient by the
order-\(d\) rotation satisfies
\[
  (t^{d-1}-1)(t^{d+1}-1)\ \mid\ V_{D_{n/d}}(t)-1
                       \quad \text{modulo }p^b.                     \tag{2}
\]
There is an exact two-variable criterion before ordinary closure,
given below. In (2) divisibility is by the **product**, including
the multiplicities of shared roots.

For a closed braid \(D=\hat\beta\), the lift is the closure of
\(\beta^n\) and \(\lambda\) is the strand count. Thus **every even
strand count excludes ordinary proper powers**. At odd width \(N>1\)
one needs \(p^{a+1}\mid N\pm1\) for each odd prime power divisor
and \(2^{a+2}\mid N\pm1\) at two. In particular widths through
six admit no proper power, widths seven and nine allow only the
exponent two, and width eleven admits none. The test also applies
to a common divisor of the power and full-twist index by absorbing
both into the base braid. This strengthens the earlier
[ordinary power bound](jones-power-residues.md) and complements
the separate [large twisted power theorem](jones-large-twisted-powers.md).
For [long repetitions of arbitrary tangles](jones-periodic-traces.md)
one can force equality with the core over the integers and in some
cases recover the full spectra on a single copy.

The method uses the state orbits underlying classical periodicity
congruences such as [Murasugi's Theorems 1 and 2](https://msp.org/pjm/1988/131-2/pjm-v131-n2-p09-s.pdf#page=2).
We retain a variable for circles surrounding the axis, then compute
the kernel of the substitution under covering.

## The annular polynomial

Write \(q=A^{-2},\ t=q^2,\ \delta=-q-q^{-1}\). Give a contractible
state circle weight \(\delta\) and a circle enclosing the hole
weight \(z\), **including** the first circle. Normalize by
\((-A^3)^{-w(D)}\), where \(w\) is writhe. Denote the result by
\(P_D(A,z)\). Thus \(P_D(A,\delta)=\delta V_D(t)\).
The ordinary bracket proofs of invariance are local in disks, so
the variable for essential circles causes no change.

Each state has a number of essential circles congruent to
\(\lambda\) modulo two by mod-two homology. Its powers of \(A\)
all have degree \(2(1-\lambda)\bmod 4\). Indeed for the oriented
smoothing the crossing weights give \(A^w\) before normalization.
The number of Seifert circles is \(1+w\bmod 2\) by the Euler
characteristic of the Seifert surface. Subtract the essential
circles to count factors of \(\delta\). Changing a smoothing
changes the crossing exponent by two and the parity of the
contractible count, since the total circle count changes by one.
This proves the degree rule. In particular, with \(s=z^2-2\),
\[
    P_D(A,z)=
     \begin{cases}
           z R_D(t,s) &\lambda\text{ odd},\\
           q R_D(t,s) &\lambda\text{ even},
     \end{cases}
     \qquad R_D\in\mathbb Z[t^{\pm1},s].                            \tag{3}
\]
For odd winding, \(V_D(t)=R_D(t,t+t^{-1})\). If a radial cut
meets \(D\) in \(W\) points then each state has at most \(W\)
essential circles, and \(\deg_s R_D\le (W-1)/2\) in the odd case.

The specialization at \(A=1,\ z=-(x+x^{-1})\) is
\[
                  P_D(1,z)=-(x^\lambda+x^{-\lambda}).              \tag{4}
\]
For any collection of components take the product of these
expressions for their individual winding numbers. It gives the
normalized bracket on crossingless diagrams. At a crossing the
normalized recurrence at 1 is minus the sum of the two resolutions,
since the normalization there is just crossing parity. If two
components of signed windings \(u,v\) join, the two resolutions
have winding \(u+v,u-v\) up to sign. If one splits, its winding
is \(u+v\) and the other resolution has winding \(u-v\), using
the orientations inherited in the split smoothing. Both identities
follow by multiplying \(x^u+x^{-u}\) by \(x^v+x^{-v}\). This
proves (4) by induction.

## State orbits, with prime power precision

For any \(j\ge1\) one has the coefficientwise congruence
\[
   P_{D_{p^j}}(A,z)\equiv P_{D_{p^{j-1}}}(A^p,z)\pmod {p^j}.        \tag{5}
\]
States not fixed by the order-\(p\) subgroup have orbits of size
\(p^j\) and disappear. Those fixed descend bijectively to the
smaller cover. Group the smaller states by their own orbits of
size \(p^i,\ 0\le i\le j-1\). Such a state is repeated
\(p^{j-1-i}\) times from a lower cover. The number of contractible
circles is therefore \(c p^{j-1-i}\) for some \(c\), while each
essential circle lifts to one essential circle. The crossing
exponents and writhe agree after scaling by \(p\). For \(p=2\)
the normalization signs also agree unless the smaller writhe is
odd, which can occur only for \(j=1\), where the signs agree
modulo two.

The two loop contributions compare
\(\delta(A)^p\) with \(\delta(A^p)\), both raised to \(c p^{j-1-i}\).
The bases agree modulo \(p\), so the powers agree modulo
\(p^{j-i}\), by the binomial theorem applied successively.
Multiplication by the orbit size proves (5). Applied repeatedly
starting from the base \(D_{n/p^{a+b-1}}\), it gives
\[
     P_{D_n}(A,z)\equiv P_{D_{n/d}}(A^d,z)\pmod {p^b}.              \tag{6}
\]

Even winding is now impossible. Any prime \(p\mid n\) would be
odd. Apply (6) at \(d=p,\ b=1,\ z=\delta(A)\) and differentiate
in \(A\). The right side has zero derivative at a root of
\(A^4=-1\) in characteristic \(p\), since it depends only on
\(A^p\) and \(\delta(A)^2\) by (3). The left side is \(\delta(A)\)
which has a simple zero there, a contradiction.

## The exact kernel

Assume odd winding. Define \(C_0(s)=2,\ C_1(s)=s\),
\(C_{r+1}(s)=s C_r(s)-C_{r-1}(s)\), so
\(C_r(t+t^{-1})=t^r+t^{-r}\). Then for any \(p^{a+b-1}\mid n\)
the following are equivalent modulo \(p^b\).
\[
 \begin{split}
      &V_{D_n}(t)=1,\\
      & C_d(s)-T-T^{-1}\ \mid\ R_{D_{n/d}}(T,s)-1
                             \quad \text{in Laurent }T
                             \text{ and polynomial }s .             \tag{7}
 \end{split}
\]
Indeed (6) and cancellation of the monic Laurent factor
\(-\delta\) identify the first with the vanishing of the right-side
difference after \(T=t^d,\ s=t+t^{-1}\).
The proposed divisor is in this kernel. Divide by it as a monic
polynomial in \(s\). Over \(\mathbb F_p\) the powers of \(s\) up
to degree \(d-1\) are independent over \(\mathbb F_p(T)\) after
substitution. The extension \(\mathbb F_p(t)/\mathbb F_p(t^d)\)
has degree \(d\) by distinct exponent residues and is purely
inseparable. Over the intermediate field obtained by adjoining
\(s\), the element \(t\) satisfies \(X^2-sX+1=0\) with distinct
roots \(t,t^{-1}\), hence already belongs to that field.
Independence modulo \(p^b\) follows by reducing a vanishing remainder
modulo \(p\), dividing its coefficients by \(p\) and inducting.
This proves (7).

Substitute \(s=T+T^{-1}\) in (7). Multiplying the divisor by
\(T^d\) gives \((T^{d-1}-1)(T^{d+1}-1)\), proving (2).
Also if \(W<2d+1\) for the quotient, (7) requires the full
annular polynomial \(R_{D_{n/d}}\) to equal one modulo \(p^b\).
This tests **all** its coefficients before filling in the hole.

## Winding

In (7) take \(b=1,\ T=1\). In characteristic \(p\) we have
\(C_d(s)=s^d\) by its defining substitution, so
\((s-2)^d\mid R_{D_{n/d}}(1,s)-1\). Put \(y=x^2\),
\(s=y+y^{-1},\ k=(\lambda-1)/2\). Equations (3),(4) give
\[
 R_{D_{n/d}}(1,y+y^{-1})-1 =
           \frac{(y^k-1)(y^{k+1}-1)}{y^k(1+y)} .                    \tag{8}
\]
The order of vanishing at \(y=1\) must be at least \(2d\),
since \(s-2=(y-1)^2/y\).

If \(k=0\), (1) holds. Otherwise exactly one of \(k,k+1\) must
be divisible by \(p\), since two simple zeros are insufficient.
Call its \(p\)-part \(P\). The order of each numerator factor is
the \(p\)-part of its exponent, by Frobenius and the simple zero
for exponents prime to \(p\). At odd \(p\) the order in (8) is
\(P+1\), so \(P>d\). At two it is \(P\), again \(P>d\).
Thus \(pd\) divides \(k\) or \(k+1\), proving (1).

## A second proof of the winding restriction in Lean

[Lean](../Proofs/JonesAnnularWinding.lean) checks (1) by coefficient
sums without using the kernel calculation. Write
\(-P_{D_{n/d}}(A,-X-X^{-1})=\sum c T^i X^k\). For odd winding use
\(T=t,\ m=2d\), for even winding \(T=q,\ m=d\). The three inputs
are symmetry in \(X,X^{-1}\), (4), and (6) at ordinary closure
with \(b=1\). In terms of the list of triples \((c,i,k)\), the
last condition says for every integer weight function \(f\)
\[
                 \sum c f(mi+k)\equiv f(1)+f(-1)\pmod p .
\]
This is equivalent to coefficientwise congruence by taking
indicators and linear combinations.

For odd winding first isolate the class 1 modulo \(m\). Exactly
one of \(\lambda,-\lambda\) belongs to this class. For each
term with \(k=1+mr\), compare its weight \(f(i+r)\) with the
weight \(f(i-r)\) of the reflected term from class \(-1\), now
measuring exponents from \(-1\). The target contributions cancel.
Choose \(f(z)=(p+1)z/2\) for odd \(p\) and \(f(z)=z(1-z)/2\)
for \(p=2\). The difference is \(r\) modulo \(p\) in both cases,
independent of \(i\). Summing at \(T=1\) now forces the surviving
\(r\) for the signed winding to vanish modulo \(p\).
This is theorem `winding`.

For even winding take \(f(e)=e,-e,0\) according as \(e\) is
\(1,3\) or even modulo four. Since \(k\) is even, the two weights
at \(di+k,di-k\) sum to zero modulo \(p\). Adding the reflected
equation gives \(p\mid4\), impossible for odd \(p\).
This is `even_impossible`. The topological identities giving the
input lists, the higher precision in (5) and the quotient test
(7) are paper proofs.
