import ArborescentTopology.ProjectionHeight

/-!
# Lifting the closed hemispheres when the branch locus is in the equator
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}

/-- At branch values continuity is forced by compactness and the singleton fibre. -/
theorem prescribed_lift {X : Type} [TopologicalSpace X] (h : BranchMap r τ K)
    {f : X → RoundThree} (c : Continuous f) {g : (f ⁻¹' Kᶜ) → W} (t : Continuous g)
    (e : ∀ x, r (g x) = f x.val) : ∃ q : X → W, Continuous q ∧ (∀ x, r (q x) = f x) ∧
      ∀ x : (f ⁻¹' Kᶜ), q x.val = g x := by
  classical
  choose v u using h.quotient.surjective
  let q (x : X) := if k : f x ∈ Kᶜ then g ⟨x,k⟩ else v (f x)
  have d (x : X) : r (q x) = f x := by
    unfold q
    split
    · exact e _
    exact u _
  have l (y : (f ⁻¹' Kᶜ)) : q y.val = g y := by
    unfold q
    rw [dite_eq_left (show f y.val ∈ Kᶜ from y.prop)]
  refine ⟨q,continuous_iff_continuousAt.mpr fun x => ?_,d,l⟩
  by_cases a : f x ∈ Kᶜ
  · have v : ContinuousOn q (f ⁻¹' Kᶜ) := continuousOn_iff_continuous_domRestrict.mpr
      (t.congr fun y => (l y).symm)
    exact v.continuousAt (((complement_open h).preimage c).mem_nhds a)
  have p := (h.fixed _).mp (show r (q x) ∈ K by rw [d];exact not_not.mp a)
  intro U m
  have b : ∀ y, r y = f x → ∀ᶠ z in 𝓝 y, z ∈ U := by
    intro y w
    have l := (h.orbit _ _).mp (w.trans (d x).symm)
    rw [p,or_self] at l
    rwa [l]
  have z := nearby h.quotient.continuous.isClosedMap b
  change ∀ᶠ y in 𝓝 x, q y ∈ U
  filter_upwards [c.continuousAt.eventually z] with y j
  exact j _ (d y)

theorem finish_lift {X : Type} [TopologicalSpace X] (h : BranchMap r τ K)
    {f : X → RoundThree} (c : Continuous f) {g : (f ⁻¹' Kᶜ) → W} (t : Continuous g)
    (e : ∀ x, r (g x) = f x.val) : ∃ q : X → W, Continuous q ∧ ∀ x, r (q x) = f x := by
  obtain ⟨q,a,b,_⟩ := prescribed_lift h c t e
  exact ⟨q,a,b⟩

theorem shrink_away (k : ∀ y ∈ K, signedHeight y = 0)
    (i : Bool) (x : Ball) {t : I} (a : t < 1) : hemi i (Ball.shrink t x) ∉ K := by
  obtain ⟨⟨u,p⟩,rfl⟩ := pt_onto x
  intro b
  have j := k _ b
  rw [Ball.shrink_pt,signedHeight,hemi,Function.comp_apply,Homeomorph.symm_apply_apply,hem_pt] at j
  have m : (t:ℝ)*u < 1 := lt_of_le_of_lt (mul_le_of_le_one_right t.prop.1 u.prop.2) a
  change -Disk.side i (1-(t:ℝ)*u) = 0 at j
  cases i <;> simp [Disk.side] at j <;> linarith

theorem ball_section (h : BranchMap r τ K) {q : Ball → RoundThree} (cv : Continuous q)
    (k : ∀ x : Ball, ∀ {t : I}, t < 1 → q (Ball.shrink t x) ∉ K) :
    ∃ a : Ball → W, Continuous a ∧ ∀ x, r (a x) = q x := by
  let U := q ⁻¹' Kᶜ
  let F (z : I × U) := q (Ball.shrink z.1 z.2.val)
  have c : Continuous F := cv.comp
    (Ball.shrink_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have a (z : I × U) : F z ∈ Kᶜ := by
    rcases (show z.1 ≤ (1:I) from z.1.prop.2).eq_or_lt with e|e
    · unfold F
      rw [e,shrink_one]
      exact z.2.prop
    exact k _ e
  let H : C(I × U,↥(Kᶜ)) := ⟨_,c.subtype_mk a⟩
  let o := pt 0 (mark (false,false))
  have b : q (Ball.shrink 0 o) ∈ Kᶜ := k o zero_lt_one
  obtain ⟨v,l⟩ := h.quotient.surjective (q (Ball.shrink 0 o))
  let p : C(U,↥(r ⁻¹' Kᶜ)) := ContinuousMap.const _ ⟨v,show r v ∈ Kᶜ by rwa [l]⟩
  have m (x) : H (0,x) = Kᶜ.restrictPreimage r (p x) := by
    apply Subtype.ext
    change q (Ball.shrink 0 x.val) = r v
    rw [l]
    exact congrArg q (Subtype.ext (by simp [Ball.shrink,times]))
  let G := h.complement.liftHomotopy H p m
  let g (x : U) := (G (1,x)).val
  have j : Continuous g := (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_val
  apply finish_lift h cv j
  intro x
  have y := congrArg Subtype.val
    (congrFun (h.complement.liftHomotopy_lifts H p m) (1,x))
  exact y.trans (congrArg q (shrink_one _))

theorem hemi_section (h : BranchMap r τ K) (k : ∀ y ∈ K, signedHeight y = 0) (i : Bool) :
    ∃ q : Ball → W, Continuous q ∧ ∀ x, r (q x) = hemi i x :=
  ball_section h (hemi_embed i).continuous (fun x _ => shrink_away k i x)

end Jones.Arborescent.Pillow.Geometry.Comparison
