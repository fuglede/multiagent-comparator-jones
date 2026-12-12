# Two-strand bracket pairing

The [Hermitian form argument](jones-tangle-tree.md) specializes
this pairing to the unit circle. Its [second-order cut identity](jones-arborescent-curvature.md)
gives a paper proof of unknot detection for arborescent knots.

Use $R = \mathbf Z[A,A^{-1}]$ and $\delta = -A^2-A^{-2}$. Write $I$ for the
two vertical arcs and $E$ for the cap and cup. A crossingless state contributes
a monomial times a power of $\delta$ to its open matching. Only internal
circles contribute factors at this stage. Stacking has identity $I$ and
satisfies $E^2 = \delta E$.

The trace joins corresponding top and bottom points and counts one fewer loop
factor than the number of resulting circles. In the basis $(I,E)$ it takes
values $(\delta,1)$. Consequently $\langle x,y\rangle = \operatorname{tr}(xy)$
has matrix and determinant

$$
  G = \begin{pmatrix}\delta&1\\1&\delta\end{pmatrix},
  \qquad \det G = \delta^2-1 = A^4+1+A^{-4}.
$$

The two probes produce $(\delta x_I + x_E, x_I+\delta x_E)$. From equality of
both probes the adjugate yields equality of both coordinates after multiplication
by $\det G$. Cancellation over $R$ follows from the highest Laurent term.
The Lean proof also works for coefficient functions with bounded support
above. For two arbitrary test tangles the probe determinant factors as
$(\delta^2-1)(a_I b_E-a_E b_I)$. Thus over $R$, two contexts with independent
bracket vectors over its fraction field force equality of framed brackets.
This is the bracket part of Sikora's two-equation criterion.
[Local TeX](../background/papers/sikora-tangle-equations/source/tangleEqns.tex)
· [Published paper](https://doi.org/10.4153/S0008414X23000755)

For an oriented closure with writhe $w$, the multiplier is
$(-A^3)^{-w}=(-1)^w A^{-3w}$. Framed bracket equality preserves the Jones
polynomial when the two oriented diagrams have equal writhe. With writhes
$w,v$, Jones equality means that the second framed bracket equals
$(-A^3)^{v-w}$ times the first. Each test of a normalized closure needs the
writhe of that closure with its chosen orientation. A replacement must also
be checked to give a one-component closure if it is to be a knot candidate.

## Lean verification

- [BracketTanglePairing.lean](../Proofs/BracketTanglePairing.lean) checks the
  stacking rules, trace on both basis diagrams, Gram matrix, determinant
  cancellation, context determinant factorization, and writhe correction.
  The coefficient implementation uses shifts on `Int → Int` for
  multiplication by $\delta$ and $\det G$.
- [TwoStrandLoops.lean](../Proofs/TwoStrandLoops.lean) supplies the
  challenge's graph-based component count for every two-strand state. With
  $k>0$ cap-cup rows there are $k-1$ internal circles and one closure circle.
  The all-vertical state closes to two circles.
- [TwoStrandBracket.lean](../Proofs/TwoStrandBracket.lean) identifies the first
  probe with the unnormalized braid state sum and the second with the same sum
  after prepending the cap-cup diagram. It proves equality with
  `jonesCoefficient` after normalization and gives a replacement theorem in
  every two-strand braid prefix. It also checks
  $\sigma_1^2 = A^2 I + (1-A^{-4})E$ in the bracket representation.

The geometric bridge to `Statement.lean` handles two-strand braid smoothings.
For a general planar tangle the algebra applies once its bracket vector and the
evaluation of its exterior as a closure context have been established. The
pairing detects equality of bracket vectors. An implication about isotopy or
Markov equivalence would require additional input.
