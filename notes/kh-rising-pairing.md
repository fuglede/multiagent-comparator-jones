# Minimum-gap Bar–Natan pivots

For a pivot of quantum shift `g`, the coefficient from `s` to `t` changes
by the product of the coefficient from `s` to the pivot target and the
coefficient from the pivot source to `t`. If that product is nonzero,
the shift of the new entry is the sum of those two shifts minus `g`.
Both shifts are at least `g`, since the pivot is minimum, so the new
shift is at least `g`. The pivot removes two basis elements in adjacent
homological degrees. Repeating the operation records pairs in
nondecreasing order of quantum shift.

The elementary contraction lowers quantum filtration by `g` and the
differential raises it by at least `g`. Their two composites preserve
the filtration, so the inclusion and retraction also preserve it.
The same argument applies to the first sequence of ordinary pivots with
shift zero. Transport of the nonzero class of a knot through both
reductions identifies its filtration with the quantum degree of the
single terminal basis element.

In ordinary reduced rank three, the decomposition contains one pair
and that single survivor. The two endpoint quantum degrees of the
pair are distinct. If a pair endpoint has nonzero quantum degree,
unit Jones requires its Euler coefficient to cancel, so it must have
the same quantum degree as the survivor. Thus one endpoint has
quantum degree zero and the other has the survivor's degree. Their
separation is at least two.

## Checks

- `./scripts/tasks lint`
- `lake build Proofs.BarNatanHomologyPairing`
- Kernel replays of the three new modules and the revised transfer
  and homology modules
- `#print axioms` on the filtered comparison, ordered reduction,
  pairing, and rank-three consequence
- A Lean evaluation on the unknot returned no pairs and survivor
  `(0,0)`. On the positive trefoil it returned one pair
  `(2,6) → (3,8)` and survivor `(0,2)`.
