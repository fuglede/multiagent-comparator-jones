import ArborescentTopology.MatchLabels

/-!
# Existence and uniqueness modulo a subgroup throughout the complement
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

variable {H : Subgroup G} {w : RoundThree}

include W in
theorem Window.dense {U : Set RoundThree} (h : U ∈ 𝓝 (atHeight (P.project x) t)) :
    ∃ u ∈ U, u ∈ visible K true := by
  have v : U ∈ map (boxMap F) (𝓝 ((0,t) : Space)) := by
    rw [box_nhds F.near.self_of_nhds.2,box_center]
    exact h
  obtain ⟨r,l,_,q⟩ := box_inside (inter_mem (box_near W.pos t) (mem_map.mp v)) W.pos
  obtain ⟨z,a,_,b⟩ := quadrants l t true true
  have k := q (stripe_sub true true a)
  exact ⟨_,k.2,(W.middle _ k.1).top.mpr (sector_bound b.2).2⟩

theorem FlatOff.hidden (h : FlatOff K c) (P : Projection K n) (e : Angle ≃ₜ K)
    (m : w ∉ K) (l : ∀ i, w ∉ visible K i) :
    ∃ (x y : K) (F : Frame P x y) (t d : ℝ), Nonempty (Window F t d c) ∧
      w = atHeight (P.project x) t := by
  obtain ⟨D⟩ := P.list
  obtain ⟨i,s,j,v,b⟩ := between P D m l
  obtain ⟨F,_⟩ := ordered_frame e P D i
  obtain ⟨d,_,k⟩ := h.window F e v b zero_lt_one
  exact ⟨_,_,F,s,d,k,j⟩

theorem FlatOff.visible_near (h : FlatOff K c) (P : Projection K n) (e : Angle ≃ₜ K)
    (m : w ∉ K) {U : Set RoundThree} (q : U ∈ 𝓝 w) :
    ∃ u ∈ U, ∃ i, u ∈ visible K i := by
  by_cases a : ∃ i, w ∈ visible K i
  · exact ⟨_,mem_of_mem_nhds q,a⟩
  obtain ⟨x,y,F,t,d,⟨Y⟩,rfl⟩ := h.hidden P e m (not_exists.mp a)
  obtain ⟨u,v,b⟩ := Y.dense q
  exact ⟨u,v,_,b⟩

theorem Labels.fits (h : FlatOff K c) (P : Projection K n) (e : Angle ≃ₜ K)
    (m : w ∉ K) (k : A.Agree H) : ∃ f, A.Fits H w f := by
  by_cases a : ∃ i, w ∈ visible K i
  · have := e.compactSpace
    obtain ⟨i,v⟩ := a
    exact ⟨_,A.fits_visible P k v⟩
  obtain ⟨x,y,F,t,d,⟨Y⟩,rfl⟩ := h.hidden P e m (not_exists.mp a)
  exact ⟨_,Y.fits A k⟩

theorem Labels.unique (h : FlatOff K c) (P : Projection K n) (e : Angle ≃ₜ K)
    (m : w ∉ K) {f g} (a : A.Fits H w f) (b : A.Fits H w g) :
    (f w)⁻¹ * g w ∈ H := by
  have l := a.self_of_nhds.1
  have r := b.self_of_nhds.1
  obtain ⟨u,⟨⟨_,p⟩,⟨_,q⟩,v,j⟩,i,k⟩ :=
    h.visible_near P e m (a.and (b.and (l.and r)))
  have d := H.mul_mem (p i k) (H.inv_mem (q i k))
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,← v,← j,
    mul_inv_rev,mul_assoc,inv_mul_cancel_left] at d
  exact d

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
