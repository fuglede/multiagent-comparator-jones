import ArborescentTopology.TwoThree

/-!
# Peripheral injectivity for either trefoil hand and for their connected sums
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Examples
open Holonomy (Injects)

def PeripheralInjection (x : Expr) := Injects (piece x).cover.embedding.continuous

variable {x : Expr}

theorem PeripheralInjection.mark (p : PeripheralInjection x) (g : M) (k : V) (h : g.det = 1) :
    Injects ((piece x).mark g k h).cover.embedding.continuous :=
  Holonomy.Injects.comp (l := (piece x).cover.embedding.continuous) p
    (Holonomy.homeo (rechart ⟨g,k⟩ h).symm)

theorem PeripheralInjection.turn (p : PeripheralInjection x) : PeripheralInjection x.turn :=
  p.mark M.turn ⟨0,1⟩ (by decide)

theorem PeripheralInjection.three (p : PeripheralInjection x) : PeripheralInjection (turn3 x) :=
  p.turn.turn.turn

theorem PeripheralInjection.twist (p : PeripheralInjection x) (b : Bool) (n : ℕ) :
    PeripheralInjection (twists b n x) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    cases b
    · exact ih.mark (M.twist 1) ⟨0,0⟩ (by decide)
    exact ih.mark (M.twist (-1)) ⟨0,0⟩ (by decide)

theorem box_injection (b : Bool) : PeripheralInjection (pairBox b) := by
  have i : Primitive (firstBox b).vec := by
    cases b
    · exact ⟨0,-1,rfl⟩
    exact ⟨0,1,rfl⟩
  have j : Primitive (secondBox b).vec := by
    cases b
    · exact ⟨0,1,rfl⟩
    exact ⟨0,-1,rfl⟩
  have k : Primitive (pairBox b).vec := by
    cases b
    · exact ⟨0,-1,rfl⟩
    exact ⟨0,1,rfl⟩
  obtain ⟨p,s⟩ := profile i
  obtain ⟨q,t⟩ := profile j
  have h := (profile k).1
  obtain ⟨_,_,_,x,y⟩ := denominators b
  apply Holonomy.detect_pair s t p q _ _ h _ _ _ Holonomy.TwoThree.infinite
  · cases b <;> unfold V.UnitVal <;> decide
  · cases b <;> unfold V.UnitVal <;> decide
  · cases b <;> decide
  · rw [x];exact Holonomy.TwoThree.two
  rw [y];exact Holonomy.TwoThree.three

theorem hand_injection (b : Bool) : PeripheralInjection (hand b) := by
  cases b
  · exact (box_injection false).three.twist true 6
  exact (box_injection true).turn.twist false 6

theorem partner_injection : PeripheralInjection partner := (hand_injection false).three

theorem series_injection (b : Bool) (cs : List Bool) : PeripheralInjection (series b cs) := by
  induction cs with
  | nil => exact hand_injection b
  | cons c cs _ =>
    have u := (left_data (Examples.single c)).1
    obtain ⟨v,q,_⟩ := left_data (good b cs)
    exact Holonomy.detect_sum (C := (piece (hand c)).cover) (profile u).2 (profile v).2
      (hand_injection c) q

end Jones.Arborescent.Pillow.Geometry.Direct
