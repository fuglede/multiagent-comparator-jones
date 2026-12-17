import ArborescentTopology.MovePeripheral

/-!
# The meridian and longitude words for both trefoil hands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Examples Holonomy

abbrev Peripheral (x : Expr) (i : Bool) := AtPort (piece x).cover i
abbrev east (x : Expr) (i : Bool) := across (piece x).cover i
abbrev north (x : Expr) (i : Bool) := around (piece x).cover i

theorem port_turn (x : Expr) (i j) :
    ∃ e : Peripheral x.turn i ≃* Peripheral x j,
      e (east _ i) = north x j ∧ e (north _ i) = (east x j)⁻¹ := by
  obtain ⟨e,a,b⟩ := port_change (piece x).cover ⟨M.turn,⟨0,1⟩⟩ (by decide) i j
  simp only [M.turn,zpow_zero,neg_neg,zpow_one,zpow_neg_one,one_mul,mul_one] at a b
  exact ⟨e,a,b⟩

theorem change_three (x : Expr) (i j) :
    ∃ e : Peripheral (turn3 x) i ≃* Peripheral x j,
      e (east _ i) = (north x j)⁻¹ ∧ e (north _ i) = east x j := by
  unfold turn3
  obtain ⟨e,a,b⟩ := port_turn x.turn.turn i j
  obtain ⟨f,c,d⟩ := port_turn x.turn j j
  obtain ⟨g,u,v⟩ := port_turn x j j
  refine ⟨(e.trans f).trans g,?_,?_⟩
  · rw [MulEquiv.trans_apply,MulEquiv.trans_apply,a,d,map_inv,u]
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,b,map_inv,c,map_inv,v,inv_inv]

def handed (b : Bool) {G : Type} [Group G] (x : G) := if b then x⁻¹ else x

theorem change_step (x : Expr) (b i) :
    ∃ e : Peripheral (Moves.step b x) i ≃* Peripheral x i,
      e (east _ i) = east x i * handed (!b) (north x i) ∧ e (north _ i) = north x i := by
  cases b
  · obtain ⟨e,a,c⟩ := port_change (piece x).cover ⟨M.twist 1,⟨0,0⟩⟩ (by decide) i i
    simp only [M.twist,zpow_zero,neg_zero,zpow_one,zpow_neg_one,one_mul] at a c
    exact ⟨e,a,c⟩
  obtain ⟨e,a,c⟩ := port_change (piece x).cover ⟨M.twist (-1),⟨0,0⟩⟩ (by decide) i i
  simp only [M.twist,zpow_zero,neg_neg,neg_zero,zpow_one,one_mul] at a c
  exact ⟨e,a,c⟩

theorem change_twists (x : Expr) (b i) (n : ℕ) :
    ∃ e : Peripheral (twists b n x) i ≃* Peripheral x i,
      e (east _ i) = east x i * (handed (!b) (north x i))^n ∧ e (north _ i) = north x i := by
  induction n with
  | zero => exact ⟨MulEquiv.refl _,by rw [pow_zero,mul_one];rfl,rfl⟩
  | succ n ih =>
    rw [twists]
    obtain ⟨e,h,k⟩ := change_step (twists b n x) b i
    obtain ⟨f,u,v⟩ := ih
    refine ⟨e.trans f,?_,by rw [MulEquiv.trans_apply,k,v]⟩
    rw [MulEquiv.trans_apply,h,map_mul,u,pow_succ,mul_assoc]
    cases b <;> simp [handed,map_inv,v]

theorem hand_words (b i : Bool) :
    ∃ e : Peripheral (hand b) i ≃* Peripheral (pairBox b) false,
      e (east _ i) = handed (!b) (north (pairBox b) false) * east (pairBox b) false ^ 6 ∧
      e (north _ i) = handed b (east (pairBox b) false) := by
  cases b
  · rw [show hand false = twists true 6 (turn3 (pairBox false)) from rfl]
    obtain ⟨e,h,k⟩ := change_twists (turn3 (pairBox false)) true i 6
    obtain ⟨f,u,v⟩ := change_three (pairBox false) i false
    refine ⟨e.trans f,?_,by rw [MulEquiv.trans_apply,k,v];rfl⟩
    rw [MulEquiv.trans_apply,h,map_mul,map_pow,u]
    simp [handed,v]
  rw [show hand true = twists false 6 (pairBox true).turn from rfl]
  obtain ⟨e,h,k⟩ := change_twists (pairBox true).turn false i 6
  obtain ⟨f,u,v⟩ := port_turn (pairBox true) i false
  refine ⟨e.trans f,?_,by rw [MulEquiv.trans_apply,k,v];rfl⟩
  rw [MulEquiv.trans_apply,h,map_mul,map_pow,u]
  simp [handed,v]

end Jones.Arborescent.Pillow.Geometry.Direct
