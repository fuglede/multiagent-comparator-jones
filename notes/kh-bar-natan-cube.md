# Reduced Bar–Natan braid cube

Work over `Bool` with XOR for addition and AND for multiplication. The
reduced subcomplex fixes the marked circle to the idempotent `X`. The
other idempotent is `1 + X`, encoded by `false`. The diagonal
multiplication and comultiplication are the characteristic-two
deformation at parameter one. [Turner’s calculation](https://arxiv.org/abs/math/0411225)

For a fixed vertex coloring, a bit may vary exactly when the four ends
of its crossing share a color. For each such coloring, pairing states
along the first free bit contracts the corresponding subcube. When every
bit is forced, color agrees along unaffected strands and flips at every
crossing along each of the original crossing strands. Column parity also
flips there. The XOR with column parity is constant along the original
closed graph. For a knot, the marked color determines the constant.
The resulting coloring alternates by column and selects the vertical
smoothing. In the cube conventions this selects a `1` exactly at the
negative crossings and places the canonical state in homological degree
zero.

In the ordinary basis the added merge term sends `X ⊗ X` to `X`,
and the added split term sends `1` to `1 ⊗ 1`. The edge height increases
by one, so each correction raises quantum degree by two. The marked
circle keeps its label under the tensor change of basis. The next step
is to conjugate the entire geometric edge matrix and transfer the local
degree computation to the ordinary graded cube.

## Checks

- `./scripts/tasks lint`
- `lake build Proofs.BarNatanDifferential Proofs.BarNatanBasisChange`
- `lake env leanchecker -v` on each of the four new modules
- `#print axioms` on the canonical state, the contraction, the homology
  equivalence, the local expansions, and the reduced basis change
