import Proofs.FiveStrandSignedPass
import Proofs.MatchingJonesEvaluation

/-!
# Jones detection for the five-strand signed-pass family

The packed matching trace filters the signings whose first two passes
start positive. Each survivor has an Artin replay to a covered braid.
Cyclic pass rotation then supplies the result for every signing.
-/

namespace Jones.FiveStrandSignedPass

open BoundaryMatchingTransfer

private abbrev Recipe := List (Fin 16 × Fin 16) × List (BraidReduction.Edit 4)

-- Group together all sign pairs that share the same sequence of edits.
private def recipes : List Recipe := [
  ([(1,9), (1,13), (7,11), (7,15)],
    [.cycle 3, .braid 1 1 3, .cycle 14, .braid 0 0 0, .cycle 13,
     .braid 0 0 1, .cycle 13, .cancel 0 2, .cycle 3, .braid 1 1 2,
     .cycle 12, .braid 0 0 0, .cycle 12, .cancel 0 1, .braid 0 0 1]),
  ([(1,11), (1,15), (7,9), (7,13)],
    [.cycle 3, .braid 1 1 3, .cycle 14, .braid 0 0 0, .cycle 13,
     .braid 0 0 1, .cycle 13, .cancel 0 2, .braid 0 0 2, .cycle 2,
     .braid 0 0 1, .cycle 10, .braid 0 0 0, .cycle 2, .cancel 0 1,
     .braid 0 0 3]),
  ([(3,1), (15,7)],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 2, .cancel 0 2, .cycle 5, .braid 0 0 1,
     .cycle 2, .cancel 0 2]),
  ([(3,3)],
    [.braid 0 0 2, .cycle 13, .braid 0 0 1, .cycle 13, .braid 0 0 1,
     .cycle 13, .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 12,
     .braid 0 0 0, .cycle 12, .cancel 0 1, .braid 0 0 1]),
  ([(7,1)],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 2, .cancel 0 2, .cycle 6, .braid 0 1 2]),
  ([(7,3), (15,3)],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1,
     .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5,
     .braid 0 0 1, .cycle 10, .cancel 0 1]),
  ([(9,13), (9,15)],
    [.cycle 3, .braid 1 1 3, .cycle 3, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 4, .braid 0 0 1,
     .cycle 14, .cancel 0 1, .cycle 2, .braid 0 0 0, .cycle 2,
     .cancel 0 1, .cycle 3, .braid 0 0 1, .cycle 2, .cancel 0 4]),
  ([(11,9), (15,9)],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 9, .braid 0 0 1, .cycle 2, .braid 0 0 1, .cycle 2,
     .cancel 0 2, .braid 0 0 3, .cycle 2, .braid 0 0 2, .cycle 11,
     .braid 0 0 1, .cycle 12, .cancel 0 1, .cycle 2, .braid 0 0 0]),
  ([(11,11)],
    [.cycle 7, .braid 1 1 3, .cycle 3, .braid 0 0 0, .cycle 13,
     .braid 0 0 0, .cycle 12, .braid 1 1 2, .cycle 4, .braid 0 0 1,
     .cycle 14, .cancel 0 1, .cycle 10, .braid 0 0 0, .cycle 2,
     .braid 0 1 1, .cycle 9, .braid 0 0 1, .cycle 2, .cancel 0 2,
     .cycle 6, .braid 1 1 2, .cycle 3, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 2, .cancel 0 0]),
  ([(13,13)],
    [.cycle 3, .braid 1 1 3, .cycle 3, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 13, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 1, .cycle 1, .braid 0 0 2, .cycle 2,
     .braid 0 0 1, .cycle 4, .braid 0 0 1, .cycle 11, .braid 0 0 1,
     .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 3]),
  ([(13,15)],
    [.cycle 3, .braid 1 1 3, .cycle 3, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 13, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 1, .braid 0 0 0, .cycle 7, .braid 0 0 1,
     .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 2, .cycle 1,
     .braid 0 0 1, .cycle 10, .cancel 0 1]),
  ([(15,1)],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 2, .cancel 0 2, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 2, .cancel 0 0]),
  ([(15,5)],
    [.cycle 3, .braid 1 1 3, .cycle 3, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 4, .braid 0 0 1,
     .cycle 14, .cancel 0 1, .cycle 2, .braid 0 0 0, .cycle 2,
     .cancel 0 1, .cycle 4, .braid 0 1 4]),
  ([(15,11)],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 11, .braid 0 0 1,
     .cycle 2, .braid 0 0 1, .cycle 11, .braid 0 0 1, .cycle 2,
     .cancel 0 2, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1,
     .cycle 10, .cancel 0 1])
]

private def hasRecipe (w : BraidWord 4) : Bool :=
  recipes.any fun group => group.1.any fun (a,b) => w == word a b

private theorem recipes_checked :
    recipes.all (fun group => group.1.all fun (a,b) =>
      BraidReduction.checkTo (word a b) covered group.2) = true := by
  decide +kernel

private theorem hasRecipe_detects {a b : Fin 16} (recipe : hasRecipe (word a b) = true)
    (unit : jonesCoefficient ⟨4,word a b⟩ = oneCoefficient) : IsUnknot ⟨4,word a b⟩ := by
  obtain ⟨group, member, pair⟩ := List.any_eq_true.mp recipe
  obtain ⟨⟨c,d⟩, listed, same⟩ := List.any_eq_true.mp pair
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp recipes_checked group member) (c,d) listed
  rw [beq_iff_eq.mp same] at unit ⊢
  exact isUnknot_of_replay accepted unit

private def positiveMasks : List (Fin 16) :=
  (List.finRange 8).map fun i => Fin.ofNat 16 (2*i.val+1)

private theorem mem_positiveMasks (a : Fin 16) (positive : firstPositive a = true) :
    a ∈ positiveMasks := by
  revert a
  decide +kernel

private def row (a : Fin 16) : List (BraidWord 4) := positiveMasks.map (word a)

set_option maxHeartbeats 3000000 in
private theorem packed_coverage :
    positiveMasks.all (fun a => (packedUnitAtTwoFor indexOrder (row a)).all hasRecipe) = true := by
  decide +kernel

/-- The Jones polynomial detects the unknot throughout the signed-pass family. -/
theorem detects (a b : Fin 16) (unit : jonesCoefficient ⟨4,word a b⟩ = oneCoefficient) :
    IsUnknot ⟨4,word a b⟩ := by
  refine detects_of_positive_starts (fun p q pSign qSign pqUnit => ?_) a b unit
  have eligible := unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
    Strands5.loops_le_one (word p q) pqUnit
  have fits : ∀ w ∈ row p, w.map Crossing.index = indexOrder := by
    intro w member
    obtain ⟨q',_,rfl⟩ := List.mem_map.mp member
    exact word_indices p q'
  have listed : word p q ∈ packedUnitAtTwoFor indexOrder (row p) :=
    mem_packedUnitAtTwoFor_of_unitAtTwo fits (List.mem_map_of_mem (mem_positiveMasks q qSign)) eligible
  have recipe := List.all_eq_true.mp (List.all_eq_true.mp packed_coverage p (mem_positiveMasks p pSign))
    (word p q) listed
  exact hasRecipe_detects recipe pqUnit

end Jones.FiveStrandSignedPass
