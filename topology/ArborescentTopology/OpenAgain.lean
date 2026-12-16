import ArborescentTopology.TenTiles

/-!
# Shortening a vertically closed knot while retaining a cap for gluing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Trimming

open Ball SumBall Screen Three Extremal Redraw
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

open Insertion

variable {A B : Set Ball} {x y : Expr} {d : Presentation} {p : Picture d}
variable {ρ : Marks} {s t : V} {n m : ℤ}

theorem cap_motion (h : Relative A B) : Ambient (closeCap A) (closeCap B) :=
  (numerator_relative h (.refl Screen.vertical)).transport Three.round

/-- Load the vertical closure with a distinguished flat tangle.
After shortening it can be removed from either end. -/
theorem reopen (a : Placed join x A) (h : Trace ρ x Raw.infBox p) (w : p.Words s t n) :
    ∃ B, Collared B ∧ Draws B n ∧ Ambient (closeCap A) (closeCap B) := by
  have v := Weighted.infinity (load_cap collared_flat true (distinguished collared_flat true))
  have b := shorten h w (Weighted.plain flat a) v
  rw [add_zero,add_zero] at b
  obtain ⟨B,i,c,u,r⟩ := b.2 rfl
  have g : Ambient (capClose A) (numerator A (attach true Screen.vertical flat)) :=
    numerator_relative (.refl A) (neutral vertical_collared)
  exact ⟨B,c,u,((g.trans r).transport Three.round).trans (cap_motion (Listing.remove_flat c i))⟩

theorem zero : Draws flat 0 := ⟨.flat,_,rfl,.refl _,rfl⟩

theorem empty : Unknotted (closeCap flat) :=
  all_rational (x := .flat) (y := Raw.infBox) join trivial trivial
    (by unfold V.UnitVal; decide) _ _ rfl infinity

theorem capped (a : Draws A n) : ClosedDraw (capClose A) n := by
  have v : Draws Screen.vertical 0 := ⟨Raw.infBox,_,infinity,.refl _,rfl⟩
  simpa only [add_zero,capClose] using a.close v

variable {K L : Set RoundThree}

theorem connected (h : Ambient K L) : IsConnected K ↔ IsConnected L := by
  have f {A B : Set RoundThree} (r : Ambient A B) (t : IsConnected A) : IsConnected B := by
    obtain ⟨H,_,e⟩ := r
    rw [← e]
    exact t.image _ (H.atTime 1).continuous.continuousOn
  exact ⟨f h,f h.symm⟩

theorem joint (a : Draws A n) (b : Draws B m) :
    IsConnected (closeCap (join A B)) ↔ IsConnected (closeCap A) ∧ IsConnected (closeCap B) := by
  obtain ⟨d,u,_⟩ := a.diagram
  obtain ⟨e,v,_⟩ := b.diagram
  rw [connected (cap_motion (join_relative u v)),connected (cap_motion u),connected (cap_motion v)]
  change IsConnected ((d.sum e).close .vertical) ↔
    IsConnected (d.close .vertical) ∧ IsConnected (e.close .vertical)
  rw [Diagram.connected_iff,Diagram.connected_iff,Diagram.connected_iff]
  simp only [Diagram.SingleCycle,Diagram.wires]
  cases d.wires <;> cases e.wires <;> unfold Diagram.Wiring.single <;> decide

/-- An actual vertical cut with two individually drawable tangles. -/
def Cut (K L M : Set RoundThree) :=
  ∃ (A B : Set Ball) (n m : ℤ), Collared A ∧ Collared B ∧ Draws A n ∧ Draws B m ∧
    Ambient K (closeCap (join A B)) ∧ L = closeCap A ∧ M = closeCap B

theorem Cut.connected_iff {M} (a : Cut K L M) : IsConnected K ↔ IsConnected L ∧ IsConnected M := by
  obtain ⟨A,B,n,m,_,_,p,q,f,rfl,rfl⟩ := a
  exact (connected f).trans (joint p q)

end Jones.Arborescent.Pillow.Geometry.Trimming
