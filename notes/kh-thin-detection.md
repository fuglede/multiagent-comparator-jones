# A reduced Khovanov support condition for Jones detection

At each quantum degree `j`, let `E_j` and `O_j` be the total rational
dimensions in even and odd homological degrees. The Euler coefficient is
`E_j − O_j`, while the corresponding unsigned rank is

```text
E_j + O_j = |E_j − O_j| + 2 min(E_j, O_j).
```

[Lean](../Proofs/KhovanovParity.lean) checks this identity using a finite
list of bidegrees with one entry per basis vector. The support condition
is that each quantum degree has a common homological parity among its
nonzero groups. The parity may vary between quantum degrees. In that case
each minimum vanishes, and unit graded Euler characteristic leaves just
one generator in quantum degree zero, of even homological parity.

A sufficient condition is for all support to have `j − 2i ≡ δ (mod 4)`
for a fixed `δ`. At fixed `j` this forces `i` to have the same parity
for all generators. Support on a single diagonal `j − 2i = δ` is a
special case. The quasi-alternating family, including alternating knots,
has reduced Khovanov homology supported on a single such diagonal.
[Manolescu–Ozsváth, *On the Khovanov and knot Floer homologies of quasi-alternating links*, Theorem 1](https://arxiv.org/abs/0708.3249)

## From rank one to the braid conclusion

Use ordinary even reduced Khovanov cohomology over `ℚ`. The rank inequality
in Kronheimer–Mrowka follows by rationalizing their integral spectral
sequence. The identification with sutured instanton knot homology is
available over `ℚ`, and the latter has dimension greater than one for a
nontrivial knot. Rational rank one therefore suffices even if the
integral Khovanov groups have torsion. This inference uses the rank
inequality and the rational instanton theorem. An inference from the
integral abelian group being isomorphic to `ℤ` would also require proving
the absence of torsion. If one uses a finite field of characteristic
`p`, the universal coefficient theorem gives total dimension at least
the rational rank, so rank at most one again suffices. The resulting
argument uses that coefficient field for the support test and the
rational rank inequality for detection.
[Kronheimer–Mrowka, *Khovanov homology is an unknot-detector*, §1.1](https://arxiv.org/abs/1005.4346)

The Lean theorem `isUnknot_of_jones_unit_of_parityPure` uses the coefficient
bridge in `Proofs.KhovanovEuler`. It takes the homology-level Euler identity
and the rank-one detector in the braid model as explicit hypotheses.
For classical reduced cohomology the first is Euler–Poincaré at each
quantum degree. The second uses the rational rank argument for the closure
and Markov's theorem to pass from topological unknottedness to
`IsUnknot`. These geometric and homological inputs remain external to
the Lean proof.

The missing general implication is that every knot with unit Jones
polynomial has common homological parity in each quantum degree of its
reduced rational Khovanov groups. The arithmetic identity isolates the
obstruction as a quantum degree with both even and odd contributing
groups.
