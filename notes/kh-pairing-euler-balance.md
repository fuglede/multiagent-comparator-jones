# Euler balance of the Bar–Natan pairs

For a pair from `(h,a)` to `(h+1,b)`, write `ε = (-1)^h`. Its signed
Euler contribution against weight `w` is `ε (w(a) - w(b))`. A unit
Jones polynomial gives total signed weight `w(0)`. Taking constant
weight one first shows that the survivor has even homological parity.
For every other weight, the sum of the pair contributions is therefore
`w(0) - w(S)`, where `S` is the canonical filtration degree.

The indicator of degrees at or below `cut` counts each pair crossing
the cutoff with sign `ε`. Its sum is `[0 ≤ cut] - [S ≤ cut]`.
With weight equal to quantum degree, the identity gives
`S = Σ ε(b-a)`. If `S = 0` and the ordinary rank is five, there are
two pairs. Each must be active wherever the other is active, so their
quantum intervals agree. The signs cancel in that interval, forcing
opposite source homological parities.

Orient even-source pairs upward in quantum degree and odd-source
pairs downward. The indicator of the degrees reachable from a root
has nonpositive contribution on every directed edge. Applying the
weighted identity from root zero forces reachability of `S`. When
`S = 0`, apply it from the head of any pair. If its tail were
unreachable, that pair would contribute strictly negatively and
the others would contribute nonpositively, contradicting balance.
Thus all pairs lie on directed cycles at zero filtration. If the
source parities are uniform, all orientations are strictly monotone
in one direction, so the pair list is empty.

## Checks

- `./scripts/tasks lint`
- `lake build Proofs.BarNatanPairingPaths`
- Kernel replays of the three new modules and the revised Euler module
- `#print axioms` on the weighted sum identity, the cutoff and moment
  identities, the rank-five consequence, and the path and cycle proofs
