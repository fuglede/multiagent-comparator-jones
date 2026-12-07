import Proofs.SmoothingBlockCheck
import Proofs.SmoothingBlockEmbedding
import Proofs.ClosurePermutation

/-! Prefix geometry of two adjacent rows on the same pair of strands. -/

namespace Jones.ReidemeisterTwoSmoothing

open SmoothingBlockReduction ComponentGraph ResolutionComponents

abbrev block (i : Fin n) (p q : Routing) : Rows n := [(i,p),(i,q)]

private def capLocal : List Edge := rowEdges 0 (0 : Fin 1) .capCup

private theorem capThenVertical_check : check (block (0 : Fin 1) .capCup .vertical) capLocal 0 = true := by decide +kernel
private theorem verticalThenCap_check : check (block (0 : Fin 1) .vertical .capCup) capLocal 0 = true := by decide +kernel
private theorem bothCaps_check : check (block (0 : Fin 1) .capCup .capCup) capLocal 1 = true := by decide +kernel

private def narrowBoth : Reduction (block (0 : Fin 1) .capCup .capCup) capLocal 1 :=
  reductionOfCheck _ _ _ bothCaps_check

private def embedding (i : Fin n) (p q : Routing) : Embedding 1 n (block (0 : Fin 1) p q) where
  column k := i.val + k
  gap _ := i
  valid := by intro k hk; have := i.isLt; omega
  injective := by intro x _ y _ eq; omega
  adjacent := by
    intro row _
    have eq : row.1 = 0 := by apply Fin.ext; have := row.1.isLt; simp
    simp [eq]

/-- The common cap–cup boundary diagram of the three nonvertical sectors. -/
def capDiagram (i : Fin n) : List Edge := embedDiagram 1 n (fun c => i.val+c) capLocal

noncomputable def capThenVertical (i : Fin n) : Reduction (block i .capCup .vertical) (capDiagram i) 0 :=
  (embedding i .capCup .vertical).reduction (reductionOfCheck _ _ _ capThenVertical_check)

noncomputable def verticalThenCap (i : Fin n) : Reduction (block i .vertical .capCup) (capDiagram i) 0 :=
  (embedding i .vertical .capCup).reduction (reductionOfCheck _ _ _ verticalThenCap_check)

noncomputable def bothCaps (i : Fin n) : Reduction (block i .capCup .capCup) (capDiagram i) 1 :=
  (embedding i .capCup .capCup).reduction narrowBoth

private theorem narrow_marker (c : Nat) (hc : c ≤ 1) : narrowBoth.project (1,c) = (0,2) := by
  have cases : c = 0 ∨ c = 1 := by omega
  rcases cases with rfl | rfl <;> decide +kernel

/-- The middle two vertices on the active strands form the extra circle. -/
theorem bothCaps_marker (i : Fin n) (c : Nat) (hc : c ≤ 1) :
    (bothCaps i).extended (1,i.val+c) = (0,n+1) := by
  have valid : (1,c) ∈ closedVertices 1 (block (0 : Fin 1) .capCup .capCup).length :=
    mem_closedVertices.mpr ⟨by change 1 ≤ 2; decide,hc⟩
  have marker := (embedding i .capCup .capCup).reduction_project_marker narrowBoth valid (narrow_marker c hc)
  change (bothCaps i).project (1,i.val+c) = (0,n+1) at marker
  unfold Reduction.extended
  split
  · exact marker
  · rename_i h; exact (h (show 1 ≤ 2 by decide)).elim

theorem bothCaps_marker_iff (i : Fin n) {v : Vertex} (column : v.2 ≤ n) :
    (bothCaps i).extended v = (0,n+1) ↔ v = (1,i.val) ∨ v = (1,i.val+1) := by
  constructor
  · intro eq
    rcases v with ⟨r,c⟩
    rcases r with _ | _ | r
    · rw [(bothCaps i).extended_top c column] at eq
      have := congrArg Prod.snd eq
      change c = n+1 at this
      change c ≤ n at column
      omega
    · by_cases lo : c = i.val
      · exact .inl (Prod.ext rfl lo)
      · by_cases hi : c = i.val+1
        · exact .inr (Prod.ext rfl hi)
        · have atMiddle : (bothCaps i).project (1,c) = (0,c) := by
            apply (embedding i .capCup .capCup).reduction_project_unoccupied narrowBoth 1 c
            intro j hj
            change i.val + j ≠ c
            have cases : j = 0 ∨ j = 1 := by omega
            rcases cases with rfl | rfl
            · exact Ne.symm lo
            · exact Ne.symm hi
          have move : (bothCaps i).extended (1,c) = (0,c) := by
            unfold Reduction.extended
            split
            · exact atMiddle
            · rename_i h; exact (h (show 1 ≤ 2 by decide)).elim
          rw [move] at eq
          have := congrArg Prod.snd eq
          change c = n+1 at this
          change c ≤ n at column
          omega
    · rw [(bothCaps i).extended_late _ _ (by change 2 ≤ r+2; omega) column] at eq
      have row := congrArg Prod.fst eq
      change r+2-2+1 = 0 at row
      omega
  · rintro (rfl | rfl)
    · exact bothCaps_marker i 0 (by decide)
    · exact bothCaps_marker i 1 (by decide)

theorem caps_counts (i : Fin n) (tail : Rows n) :
    componentCount (block i .capCup .capCup ++ tail) = componentCount (block i .capCup .vertical ++ tail) + 1 ∧
      componentCount (block i .capCup .vertical ++ tail) = componentCount (block i .vertical .capCup ++ tail) := by
  rw [(bothCaps i).componentCount_eq, (capThenVertical i).componentCount_eq, (verticalThenCap i).componentCount_eq, Nat.add_zero]
  exact ⟨rfl,rfl⟩

end Jones.ReidemeisterTwoSmoothing
