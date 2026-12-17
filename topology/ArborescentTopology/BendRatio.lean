import ArborescentTopology.BendScale

/-!
# A continuous positive rescaling matching prescribed height differences at all crossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

def foot (F : Angle → Space) (m : Visit n → Angle) (i : Fin n) :=
  (F (m (i,false))).1

def jump (F : Angle → Space) (m : Visit n → Angle) (i : Fin n) :=
  (F (m (i,false))).2 - (F (m (i,true))).2

theorem foot_inj (p : Marked F m s) : Function.Injective (foot F m) := by
  intro i j k
  rcases p.fibers _ _ k with l|⟨a,⟨_,l⟩|⟨l,_⟩⟩
  · exact congrArg Prod.fst (p.distinct l)
  · exact (Bool.false_ne_true (congrArg Prod.snd (p.distinct l))).elim
  exact (Bool.false_ne_true (congrArg Prod.snd (p.distinct l))).elim

theorem jump_ne (p : Marked F m s) (i) : jump F m i ≠ 0 :=
  sub_ne_zero.mpr (p.depth i).1

theorem jump_pos (p : Marked F m s) (i) : 0 < jump F m i ↔ s i = true := by
  rw [jump,sub_pos,(p.depth i).2,decide_eq_true_iff]

theorem jump_ratio (p : Marked F m s) (q : Marked G m s) (i) :
    0 < jump G m i / jump F m i := by
  rcases lt_or_gt_of_ne (jump_ne p i) with h|h
  · have l := (jump_ne q i).lt_or_gt.resolve_right
      (fun a => h.not_gt ((jump_pos p i).mpr ((jump_pos q i).mp a)))
    exact div_pos_of_neg_of_neg l h
  exact div_pos ((jump_pos q i).mpr ((jump_pos p i).mp h)) h

theorem ratio (p : Marked F m s) (q : Marked G m s) :
    ∃ a : Plane → ℝ, Continuous a ∧ (∀ x, 0 < a x) ∧
      ∀ i, jump G m i = a (foot F m i) * jump F m i := by
  let f : C(Fin n,ℝ) := ⟨fun i => jump G m i / jump F m i,continuous_of_discreteTopology⟩
  have j := continuous_of_discreteTopology.isClosedEmbedding (foot_inj p)
  obtain ⟨g,b,u⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
    (t:=Ioi (0:ℝ)) (jump_ratio p q) ⟨1,show (0:ℝ) < 1 by norm_num⟩ j
  refine ⟨g,g.continuous,b,fun i => ?_⟩
  have k : g (foot F m i) = jump G m i / jump F m i := congrFun u i
  rw [k,div_mul_cancel₀ _ (jump_ne p i)]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
