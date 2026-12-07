import Proofs.FourStrandSquaredSevenFourLongBands

/-! Refine a cap-three template only when its short band is inconclusive. -/

namespace Jones.TL₄.FoldKernelTransfer

private def capFourChoices (n : Int) : List Int :=
  if n= -3 then [-3,-4] else if n=3 then [3,4] else [n]

/-- Every capped-three boundary entry can stay at three or increase to four. -/
def sevenSquaredCapFourRefinements : List Int → List (List Int)
  | [] => [[]]
  | n::rest =>
    let tails := sevenSquaredCapFourRefinements rest
    (capFourChoices n).flatMap fun entry => tails.map (entry::·)

private theorem capFour_mem (n : Int) : capSquaredExponent 4 n ∈ capFourChoices (capSquaredExponent 3 n) := by
  by_cases low : n ≤ -3
  · have c3 : capSquaredExponent 3 n= -3 := by unfold capSquaredExponent; omega
    by_cases lower : n ≤ -4
    · have c4 : capSquaredExponent 4 n= -4 := by unfold capSquaredExponent; omega
      simp [capFourChoices,c3,c4]
    · have c4 : capSquaredExponent 4 n= -3 := by unfold capSquaredExponent; omega
      simp [capFourChoices,c3,c4]
  by_cases high : 3 ≤ n
  · have c3 : capSquaredExponent 3 n=3 := by unfold capSquaredExponent; omega
    by_cases higher : 4 ≤ n
    · have c4 : capSquaredExponent 4 n=4 := by unfold capSquaredExponent; omega
      simp [capFourChoices,c3,c4]
    · have c4 : capSquaredExponent 4 n=3 := by unfold capSquaredExponent; omega
      simp [capFourChoices,c3,c4]
  have c3 : capSquaredExponent 3 n=n := by unfold capSquaredExponent; omega
  have c4 : capSquaredExponent 4 n=n := by unfold capSquaredExponent; omega
  simp [capFourChoices,c3,c4,show n ≠ -3 by omega,show n ≠ 3 by omega]

/-- The actual cap-four list is a refinement of the actual cap-three list. -/
theorem sevenSquaredCapFourRefinement_mem (word : List Int) :
    word.map (capSquaredExponent 4) ∈ sevenSquaredCapFourRefinements (word.map (capSquaredExponent 3)) := by
  induction word with
  | nil => simp [sevenSquaredCapFourRefinements]
  | cons n rest ih =>
    exact List.mem_flatMap.mpr ⟨_,capFour_mem n,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

end Jones.TL₄.FoldKernelTransfer
