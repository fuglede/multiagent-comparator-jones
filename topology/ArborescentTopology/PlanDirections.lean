import ArborescentTopology.PlanPermutation

/-!
# The two values left by forgetting orientations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

variable {D : Plan α} {E : Plan β} {L : Source → Space}

theorem Plan.change_each [Fintype α] (D : Plan α) (π v b) :
    Move ((D.change π v).pair.part b) (D.pair.part (π b)) :=
  D.change_move (S:={b}) (U:={π b}) (π:=π) (b:=v b) (fun _ => by simp)
    (fun _ h => congrArg v (mem_singleton_iff.mp h))

theorem Plan.change_denom [Fintype α] (D : Plan α) (π v) {x : ℝ} (t : x ≠ 0) :
    (D.change π v).pair.denom x = D.pair.denom x := by
  rw [PairData.denom,PairData.denom,(D.change_each π v false).value t,
    (D.change_each π v true).value t]
  have z := π.injective.ne (show false ≠ true by decide)
  cases h : π false <;> cases k : π true <;> first | rfl | exact mul_comm _ _ | exact (z (h.trans k.symm)).elim

theorem Plan.change_both [Fintype α] (D : Plan α) (π) (h : v false = v true) :
    Move ((D.change π v).pair.both) D.pair.both :=
  D.change_move (S:=univ) (U:=univ) (π:=π) (b:=v true) (fun _ => by simp)
    (fun i _ => by cases i;exact h;rfl)

def Plan.other (D : Plan α) := D.change (Equiv.refl Bool) id

theorem undo_other (π v) (x : Source) :
    undo π (fun b => v b ^^ π b) (undo (Equiv.refl Bool) id x) = undo π v x := by
  apply Prod.ext
  · rfl
  change turnBack (v (π.symm x.1) ^^ π (π.symm x.1)) (turnBack x.1 x.2) =
    turnBack (v (π.symm x.1)) x.2
  rw [π.apply_symm_apply]
  cases v (π.symm x.1) <;> cases x.1 <;> first | rfl | exact neg_neg _

theorem Plan.change_other (D : Plan α) (π : Equiv.Perm Bool) (v) :
    D.other.change π (fun b => v b ^^ π b) = D.change π v := by
  have t (x : Source) : ((undo (Equiv.refl Bool) id x).1 ^^
      (v (undo π v x).1 ^^ π (undo π v x).1)) = v (undo π v x).1 := by
    change (x.1 ^^ (v (π.symm x.1) ^^ π (π.symm x.1))) = _
    rw [π.apply_symm_apply]
    change _ = v (π.symm x.1)
    cases v (π.symm x.1) <;> cases x.1 <;> rfl
  simp only [other,change,Function.comp_def,undo_other,id_eq,Bool.xor_assoc,t]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
