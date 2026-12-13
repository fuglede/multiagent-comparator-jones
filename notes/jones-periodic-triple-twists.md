# Several twists on triples of boundary points

Cut an annular knot along three intersections and call the
six-ended tangle \(T\). Number its ends clockwise starting at
top left. Its normalized bracket vector is \(x=(a,B)\) in the
[one- and two-dimensional blocks](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings).
Write \(c=\det B\), \(t=A^{-4}\), \(q=A^{-2}\),
\(\delta=-q-q^{-1}\), \(A_0=e^{\pi i/4}\).

Consider any number of the following operations in succession.
Move the six ends by a boundary braid \(g_j\), apply
\[
                        (\sigma_1\sigma_2)^{6 k_j}
\]
on the first three ends, then undo \(g_j\). Here the \(k_j\)
are arbitrary nonzero integers. This inserts conjugates of powers
of a **squared** full twist on three ends. The permutation and
pairing of all six ends are unchanged, as is the winding after
annular closure. The initial tangle need not be rational. Denote
the resulting tangle by \(T'\) and its blocks by \(a',B'\)
with \(c'=\det B'\). Use a dot for \(t\,d/dt\).

We give two different obstructions. Each uses only single
conjugators applied to the **original** \(T\), even when the
insertions do not commute.

## At minus one

Let \(\rho\) denote the boundary action with the crossing phase
removed, so each elementary positive move acts by \(I+qE_i\),
where \(E_i\) joins the neighboring ends and replaces them by a
cap. Write \(\pi(x)=a\) for the through coefficient and put
\[
                 h_j=\left|\pi(\rho(g_j)x)(A_0)\right|^2 .
\]
These are nonnegative integers. The through coefficient has all
exponents congruent modulo four, by the parity of the number
of state circles after ordinary closure, so its value is
an integer times a phase. This conclusion also holds for a
changed pairing of the six ends.

**Proposition (paper proof).** The block values at \(A_0\) are
unchanged. If \(a(-1)=0\), then
\[
                   \dot c'(-1)=\dot c(-1)+12\sum_j k_j h_j.        \tag{1}
\]
If a cyclic lift of \(T'\) of period four or at least eight is a
Jones-one knot, then \(a(-1)=0\) and the right side of (1) is zero.
Indeed the [three-intersection theorem](jones-periodic-three.md)
forces \(c'=a'=0\) identically. Thus for \(\dot c(-1)=0\) and
twists all of one sign, just one \(h_j>0\) excludes every such
period. More generally, replacing all \(k_j\) by \(m k_j\) allows
at most one common multiplier \(m\) when the weighted sum is nonzero.

To prove (1), use \(p_0=(1,0)\), \(P x=p_0\pi(x)\).
The diagram algebra coordinates of \(p_0\) are \(a=1,\ X=-G^{-1}\)
with the gluing matrix \(G\) in the determinant note.
The operator \(P\) is the orthogonal projection onto that line
for the Hermitian form
\[
 \langle x,y\rangle =
       (\delta^2-2)\bar a_x a_y+\operatorname{tr}(B_x^\dagger B_y).
\]
In particular the line has norm squared \(-2\) at \(A_0\).
Every boundary generator is unitary for this form on the circle
since it cancels its reflected inverse in the gluing, or by
\(E_i^\dagger=E_i,\ E_i^2=\delta E_i\). Put
\(P_j=\rho(g_j)^{-1}P\rho(g_j)\).

The normalized operation on \(x\) is
\[
            t^{12\eta_j k_j}
                  \big(I+(t^{-6k_j}-1)P_j\big),                    \tag{2}
\]
where \(\eta_j=1\) if the three chosen ends point the same way
and zero otherwise. In fact the raw action with crossing phase
removed is 1 on the through block and \(t^{6k_j}\) on the other
by the [full twist formula](jones-powers-blocks.md#generic-blocks-and-full-twist).
Restore \(A^{12k_j}\) and the writhe normalization. Each chosen
pair crosses \(4k_j\) times algebraically for parallel orientation,
so the writhe contribution is \(12k_j\) or \(-4k_j\) according
as all orientations agree or one differs. The conjugators have
opposite contributions because the intervening permutation is
trivial. This proves (2).

At \(A_0\) all the operations are the identity. The change in
the derivative vector is therefore
\(\sum_j (12\eta_j k_j x-6k_j P_j x)\) at that point. If \(a(-1)=0\)
then \(c(-1)=0\) by the [doubled-tangle identity](jones-periodic-three-determinant.md).
In pairing the change with \(x\) on the left the scalar terms
disappear since \(\langle x,x\rangle=0\). The through contribution
also vanishes since \(a(-1)=0\). As
\(B^\dagger=\operatorname{adj}B\) there, the pairing is exactly
\(\dot c'(-1)-\dot c(-1)\), by differentiation of a determinant.
But \(\langle x,P_j x\rangle=-2 h_j\) by unitarity, proving (1).

## At one and at every prime

For this second test assume \(a=0\) identically. For example
one may take **any** two four-ended tangles joined by one strand
between the top and bottom triples. Define
\[
    K=\gcd_j |k_j|,\qquad
    e_j=\left.\pi\big((\delta^2-1)P_j x\big)\right|_{A=1},
                  \qquad L=\sum_j (k_j/K)e_j .
\]
For a knot closure of winding one, each \(e_j\) is \(0,1\) or
\(-1\). Its magnitude is one exactly when after \(g_j\) all
three strings join the top triple to the bottom triple.

**Proposition (paper proof).** If the cyclic lift of \(T'\) at
any \(n>1\) is a Jones-one knot, then
\[
                             \operatorname{rad}(n)\mid L .          \tag{3}
\]
In particular \(|L|=1\) excludes every period. A single
conjugated insertion of any nonzero multiplicity that puts one
end of each string in the chosen triple already does this.
More generally, if exactly one triple has this property, its
normalized multiplicity must be divisible by every prime in \(n\).

Indeed \(Q_j=(\delta^2-1)P_j\) is integral Laurent in \(A\)
since the denominator of \(G^{-1}\) is \(\delta^2-1\).
Set
\[
 F(t)=\frac{t^{-6K}-1}{\delta^2-1},\qquad
 U_j(t)=\frac{t^{-6 k_j}-1}{t^{-6K}-1}.
\]
Both are integral Laurent since \(\delta^2-1=1+t+t^{-1}\)
and \(K\mid k_j\). Also \(F(1)=0,\ U_j(1)=k_j/K\), and
\(F\) remains nonzero modulo every prime by its extreme
coefficient. Dropping the global phase in (2) gives the product
of \(I+F U_j Q_j\). As \(\pi(x)=0\), the new scalar after
dropping the phase is \(F\) times an integral polynomial in
\(A^{\pm1}\) whose value at 1 is exactly \(L\). The
[annular congruence](jones-periodic-three-determinant.md#passing-from-a-power-to-one-copy)
requires this scalar to vanish modulo each prime in \(n\).
Cancel \(F\) over that field and evaluate at 1, giving (3).

To verify the signs and magnitudes used here, at \(A=1\) the
action factors through permutations since every crossing squares
to the identity. Both the line \(p_0\) and the covector \(\pi\)
are fixed by permutations within each triple. Thus the number
\(\pi(3\rho(g_j)^{-1}p_0)\) depends only on how many ends of the
top triple stay in that triple. Here is the full multiplication
on representatives, with indices applied from left to right.

| Number staying | Moves | Result |
|---:|---|---:|
| 3 | empty | 3 |
| 2 | 3 | −1 |
| 1 | 3, 2, 4, 3 | 1 |
| 0 | 3, 4, 5, 2, 3, 4, 1, 2, 3 | −3 |

For example \(3p_0\) has matching coefficients
\((2,1,1,2,3)\) in order \(11,12,21,22,\text{through}\).
For each move add the cap action with a loop valued at \(-2\).
The remaining factor in \(e_j\) is \(\pi(\rho(g_j)x)\) at 1.
For three through strings this is a sign, since their annular
closure has total absolute winding three across its components,
so the top coefficient has magnitude one by the
[annular specialization](jones-periodic-annulus.md#the-annular-polynomial).
For just one through string, the closure has total absolute
winding one, from the endpoint pairing, giving zero. There are
no closed strings inside the tangle. The original pairing
has just one through string since the base has winding one and
closes as a knot. Thus if the three strings become through,
the triples were mixed and the relevant table entry is a sign.
This proves the assertion and also shows that \(h_j\) is odd
in the nonzero case, by reducing the phase-free through polynomial
at \(t=-1\) and at \(t=1\) modulo two.

## Example and checks

In the [six-end script](../scripts/jones-periodic-three.py) use
matching \(12\), with a top cap on \(12\) and a bottom cap on
\(23\). Take the moves \(g_1=(2,3)\), \(g_2=(2,-3)\), read
in execution order. With \(k_1=k_2=1\) the derivatives at
minus one in the order \(a,b,c\) are
\[
                               (0,24,24).
\]
Thus both the scalar derivative and the derivative of \(1-b+c\)
vanish, but the signed squares give \(12(1+1)\), excluding
period four and all periods at least eight. Here both \(e_j=-1\),
so (3) also excludes every period containing an odd prime.

Run `python3 -S scripts/jones-periodic-three.py --self-test`
for the permutation table and direct checks with signed twists
on the five matching states. For the check of (3) the script
uses \(\dot a'(1)=-2\sum k_j e_j\), obtained from (2) by
differentiation when \(a=0\).
