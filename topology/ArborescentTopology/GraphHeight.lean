import ArborescentTopology.HeightCoordinates

/-!
# The closed ball on either side of a continuous height graph
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree} {n : ℕ}

structure GraphHeight where
  val : Space → ℝ
  cont : Continuous val
  bound : ∃ m, ∀ p, |val p| ≤ m

namespace GraphHeight

variable (g : GraphHeight)

theorem radial : Continuous (radialHeight g.val) :=
  radialHeight_cont g.cont g.bound.choose_spec

def flatten : RoundThree ≃ₜ Model := euclidean.transport poly _ (lower_scale g.val g.radial)

def cap (i : Bool) : Ball → RoundThree := g.flatten.symm ∘ hem i

theorem embed (i : Bool) : IsEmbedding (g.cap i) :=
  g.flatten.symm.isEmbedding.comp (hem_embedding i)

def level (x : RoundThree) := x.val.1.2 - raySize x * g.val (view x)

theorem height (x : RoundThree) : ∃ d : ℝ, 0 < d ∧ (g.flatten x).val.2 = d * g.level x := by
  let f := lowerHeight _ g.radial
  have n : f x.val ≠ 0 :=
    fun e => Measure.nonzero x (f.injective (e.trans (lower_scale g.val g.radial).zero.symm))
  exact ⟨_,inv_pos.mpr (poly.positive _ n),rfl⟩

theorem level_at (p : Boundary) (a : ℝ) :
    g.level (atHeight p a) = raySize (atHeight p a) * (a - g.val (direction p).val) := by
  have e := (div_eq_iff (positive_at p a).ne').mp (altitude_at p a)
  rw [level,view_at,e,mul_comm a,mul_sub]

theorem wall (i : Bool) (x : Boundary) :
    g.cap i (pt 1 x) = atHeight x (g.val (direction x).val) := by
  rw [cap,Function.comp_apply,hem_pt]
  have v : (lowerHeight _ g.radial).symm (Three.cone i 1 x).val =
      onRay x (g.val (direction x).val) := by
    simp [lowerHeight,Three.cone,onRay,times,radialHeight,(direction x).prop]
  apply Subtype.ext
  change dilate (euclidean.length ((lowerHeight _ g.radial).symm (Three.cone i 1 x).val))⁻¹
    ((lowerHeight _ g.radial).symm (Three.cone i 1 x).val) = _
  rw [v]
  rfl

theorem upper (x : RoundThree) : x ∈ Set.range (g.cap false) ↔ 0 ≤ g.level x := by
  obtain ⟨d,k,v⟩ := g.height x
  rw [← mul_nonneg_iff_of_pos_left k,← v]
  obtain ⟨i,u,p,z⟩ := cone_onto (g.flatten x)
  rw [← z]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨⟨t,q⟩,rfl⟩ := pt_onto y
    rw [z,← e,cap,Function.comp_apply,Homeomorph.apply_symm_apply,hem_pt]
    exact sub_nonneg.mpr t.prop.2
  intro b
  have a : Three.cone false u p = Three.cone i u p := by
    cases i
    · rfl
    change 0 ≤ -(1-(u:ℝ)) at b
    exact cone_eq.mpr ⟨rfl,.inr rfl,.inr (Subtype.ext (show (u:ℝ) = 1 by linarith [u.prop.2]))⟩
  exact ⟨pt u p,by rw [cap,Function.comp_apply,hem_pt,a,z,Homeomorph.symm_apply_apply]⟩

theorem lower (x : RoundThree) : x ∈ Set.range (g.cap true) ↔ g.level x ≤ 0 := by
  obtain ⟨d,k,v⟩ := g.height x
  rw [← mul_le_mul_iff_right₀ k,mul_zero,← v]
  obtain ⟨i,u,p,z⟩ := cone_onto (g.flatten x)
  rw [← z]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨⟨t,q⟩,rfl⟩ := pt_onto y
    rw [z,← e,cap,Function.comp_apply,Homeomorph.apply_symm_apply,hem_pt]
    exact neg_nonpos.mpr (sub_nonneg.mpr t.prop.2)
  intro b
  have a : Three.cone true u p = Three.cone i u p := by
    cases i
    · change 1-(u:ℝ) ≤ 0 at b
      exact cone_eq.mpr ⟨rfl,.inr rfl,.inr (Subtype.ext (show (u:ℝ) = 1 by linarith [u.prop.2]))⟩
    rfl
  exact ⟨pt u p,by rw [cap,Function.comp_apply,hem_pt,a,z,Homeomorph.symm_apply_apply]⟩

theorem edge (i : Bool) (x : Ball) (a : g.level (g.cap i x) = 0) : ∃ p, x = pt 1 p := by
  obtain ⟨_,-,v⟩ := g.height (g.cap i x)
  rw [a,mul_zero,cap,Function.comp_apply,Homeomorph.apply_symm_apply] at v
  obtain ⟨⟨u,p⟩,rfl⟩ := pt_onto x
  rw [hem_pt] at v
  have e : u = 1 := by
    apply Subtype.ext
    change (u:ℝ) = 1
    cases i <;> simp [Three.cone] at v <;> linarith
  exact ⟨p,by rw [e]⟩

end GraphHeight

end Jones.Arborescent.Pillow.Geometry.Screen
