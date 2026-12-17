import ArborescentTopology.MiddlePatch

/-!
# The Dehn relation for region labels of a flat transport
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {G : Type} [Group G] {c : Cochain RoundThree G}
variable {P : Projection K n}

open Winding LocalCrossing Patch
variable {x y : K} {F : Frame P x y} {r t d : ℝ} {a b : Bool}

variable {z : Space}

variable (W : Window F t d c) (A : Labels K c)

theorem quadrants (l : 0 < d) (t : ℝ) (a b) :
    ∃ z, z ∈ stripe d t true b ∧ z ∈ stripe d t false a ∧ z.1 ∈ quad d a b := by
  obtain ⟨x,u⟩ := (sector_connected l a).nonempty
  obtain ⟨y,v⟩ := (sector_connected l b).nonempty
  have p : t ∈ Set.Ioo (t-d) (t+d) := ⟨by linarith,by linarith⟩
  exact ⟨((x,y),t),⟨⟨abs_lt.mp (sector_bound u).1,v⟩,p⟩,
    ⟨⟨u,abs_lt.mp (sector_bound v).1⟩,p⟩,u,v⟩

theorem sector_mono (h : d < r) (b) : sector d b ⊆ sector r b := by
  cases b
  · exact Set.Ioo_subset_Ioo (neg_le_neg h.le) le_rfl
  exact Set.Ioo_subset_Ioo le_rfl h.le

theorem Window.factor (S : Sectors F r) (h : d < r) (a b) :
    A.onRegion (P := P) ⟨S.zone a b,S.room a b⟩ =
      (W.ratio A true b)⁻¹ * W.ratio A false a := by
  obtain ⟨u,m,k,v⟩ := quadrants W.pos t a b
  have j := S.include_quad a b (show u.1 ∈ quad r a b from
    ⟨sector_mono h a v.1,sector_mono h b v.2⟩)
  rw [← A.constant _ j u.2,← W.compare_stripe A true b m,← W.compare_stripe A false a k,
    mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  rfl

variable {e : Angle ≃ₜ K} {D : Crossings K n}

theorem Labels.relation (h : FlatOff K c) (L : Atlas P D e) (i : Fin n) :
    A.onRegion (L.face i false true) * (A.onRegion (L.face i false false))⁻¹ =
    A.onRegion (L.face i true true) * (A.onRegion (L.face i true false))⁻¹ := by
  obtain ⟨s,a,b⟩ := exists_between (D.above i)
  obtain ⟨d,r,⟨W⟩⟩ := h.window (L.frame i) e a b (L.square i).pos
  have v (x y) : A.onRegion (L.face i x y) = (W.ratio A true y)⁻¹ * W.ratio A false x :=
    W.factor A (L.square i) r x y
  simp only [v,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem Labels.diagram (h : FlatOff K c) (P : Projection K n) (k : 0 < n)
    {π : Equiv.Perm (Visit n)} (p : CircuitOrder.Next (D.index e) π) :
    ∃ B : PlanarData π (rooms P.shadow), Coloring.Dehn B A.onRegion := by
  obtain ⟨L⟩ := atlas P D e
  obtain ⟨B,r⟩ := L.planar k p
  refine ⟨B,fun i => ?_⟩
  rw [r]
  exact A.relation h L i

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
