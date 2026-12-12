# Extracting knot candidates from framed tangle equations

The [rational filling test](jones-rational-fillings.md) bounds the
number of possible unit Jones slopes by two unless boundary operations
give a monomial multiple of the horizontal bracket. This is precisely
the exceptional bracket considered below, up to framing normalization.

Use Sikora's horizontal convention. The bracket basis is the horizontal
matching $\langle 0\rangle$ followed by the side cap-cup matching
$\langle\infty\rangle$. Numerator closure joins the two top ends and the
two bottom ends. With horizontal stacking, this is the pairing of the
two-strand bracket task. A clockwise quarter-turn swaps the coordinates.
The integral context $\langle 1\rangle$ has vector $(A^{-1},A)$ in this
convention. This specifies the crossing by its bracket weights.
[Sikora §§5 and 9](https://doi.org/10.4153/S0008414X23000755)

## From a framed system to two knot probes

1. Choose distinct **unframed** rational slopes for the framed contexts
   $T_0,T_1$. Suppose $X,Y$ solve the same two **framed** equations
   $N(X+T_i)=N(Y+T_i)=L_i$. The two closures then agree as framed brackets.
   By Sikora's Corollary 7.2 the contexts have distinct projective bracket
   vectors. The closure-probe determinant factors as $\delta^2-1$ times
   their coordinate determinant. Cancellation over $\mathbb Z[A^{\pm1}]$
   gives $[X]=[Y]$ by Theorem 8.1. The repository checks the determinant
   factorization and cancellation criterion.
   [Sikora §§7–8](https://doi.org/10.4153/S0008414X23000755)
2. Require $X$ rational and $Y\ne X$ as framed tangles, relative to the
   boundary. Use the same invertible sequence of quarter-turns, integral
   additions $\langle\pm1\rangle$, and framing twists on both sides, taking
   $X$ to the untwisted $\langle0\rangle$. Rationality supplies this sequence.
   Bracket equality survives each move and distinctness survives invertibility.
   The image $Z$ of $Y$ therefore has $[Z]=(1,0)$ and is distinct from the
   untwisted $\langle0\rangle$. This is the reduction in the proof of
   Theorem 9.2(c), used for Theorem 1.3.
   [Sikora §9](https://doi.org/10.4153/S0008414X23000755)
3. Make the two closures $K_0=N(RZ)$ and $K_1=N(RZ+\langle1\rangle)$.
   Lean checks that the two bracket polynomials are $1$ and $-A^3$.
   To certify the knot hypothesis independently, check that $RZ$ has
   no closed components and that its proper arcs pair the ends on
   each side of the disk. Adding the half-twist permutes only the
   two right ends. The checked four-endpoint graph says this condition
   is equivalent to both probes having one component. For an explicit
   challenge witness one can also check `IsKnot` on each closure braid.
4. For blackboard representatives with framings $0$ and $1$, the writhe
   factors $(-A^3)^0$ and $(-A^3)^{-1}$ in the normalization yield unit
   Jones coefficients. For the geometric reduction, Lemma 9.1 uses that
   the normalized Jones polynomial of a knot cannot be a monomial
   other than 1. Thus the monomial brackets above yield unit Jones and
   the displayed framings once knothood has been established.
   [Sikora, Lemma 9.1](https://doi.org/10.4153/S0008414X23000755)
5. If both probe knots were unknotted, their framings would give the
   pair $U^0,U^1$. Lemma 4.1 then forces $RZ=\langle\infty\rangle^0$,
   contradicting the relative-boundary distinction in step 2. Thus at
   least one probe is a nontrivial knot with unit Jones. To select a
   witness directly, an independent nontriviality certificate for
   one probe can also be used. The Lean implication takes the braid
   realizations, both knot checks and the exclusion of two unknots
   as explicit inputs.
   [Sikora, Lemma 4.1](https://doi.org/10.4153/S0008414X23000755)

## Two checks on the hypotheses

The unframed pair $N(X)=U=N(X+\langle1\rangle)$ has the two rational
solutions $\langle\infty\rangle$ and $\langle-1/2\rangle$ by Lemma 3.2.
Adding $f$ framing twists to the first gives probe framings $(f,f+1)$.
Adding $g$ to the second gives $(g+2,g-1)$ by the closure diagrams in
the proof of Lemma 4.1. Their framing differences are $+1$ and $-3$.
Lean checks that the pair of framed brackets cannot coincide for any
$f,g$. This explains exactly why the unframed coincidence supplies
no input to step 1. The signed shifts use the closure diagrams and
the proof's $g=n-2$ convention for first probe framing $n$.
[Sikora, Lemmas 3.2 and 4.1](https://doi.org/10.4153/S0008414X23000755)

For the component obstruction, take Eliahou–Kauffman–Thistlethwaite's
prime two-component link $LL_2(2)$, with bracket $\delta=-A^2-A^{-2}$
in their zero-writhe diagram. Cut an arc in one component and tie the
resulting long link into one horizontal strand of $\langle0\rangle$.
Resolving the long-link diagram leaves one proper arc in every state.
Closing that arc contributes the distinguished circle, so the scalar
of the tied-in tangle is its normalized-circle bracket $\delta$.
The resulting vector is $(\delta,0)$ and the uncut link component
persists as a closed component. After rotation, both probes have
two components and the framed values are $\delta$ and $-A^3\delta$.
With the respective diagram writhes 0 and 1, each normalizes to
$\delta$. Lean checks both the persistent factor and the counts in
the endpoint model. This example misses the exact bracket equality
in step 1 and the one-component check in step 3.
[Eliahou–Kauffman–Thistlethwaite, §4.1 and Theorem 4.1](https://doi.org/10.1016/S0040-9383(02)00012-5)

The current reduction supplies a criterion and worked obstructions.
The framed-tangle model, rational straightening, and Lemmas 4.1 and 9.1
are literature inputs. A concrete witness still requires a distinct
framed tangle with the exact bracket of a rational tangle, together
with closure braids and the stated certifications.
