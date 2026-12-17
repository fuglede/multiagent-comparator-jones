import ArborescentTopology.DoubleRankBound

/-!
# Choosing the point at infinity on the projection sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

def north : Round := ⟨((0,0),1),by norm_num [squares]⟩

theorem pole_iff (p : Round) : 1 - p.val.2 = 0 ↔ p = north := by
  constructor
  · intro h
    have q := p.prop
    unfold squares at q
    rw [← sub_eq_zero.mp h] at q
    exact Subtype.ext (Prod.ext (Prod.ext (sq_eq_zero_iff.mp
      (show p.val.1.1^2 = 0 by nlinarith [sq_nonneg p.val.1.2])) (sq_eq_zero_iff.mp
      (show p.val.1.2^2 = 0 by nlinarith [sq_nonneg p.val.1.1]))) (sub_eq_zero.mp h).symm)
  rintro rfl
  exact sub_self _

def offset (p : Round) (x : Space) :=
  x.1.1 * p.val.1.1 + x.1.2 * p.val.1.2 + x.2 * (p.val.2-1)

def step (p : Round) (x : Space) (r : ℝ) : Space :=
  ((x.1.1 - r * p.val.1.1,x.1.2 - r * p.val.1.2),x.2 - r * (p.val.2-1))

theorem length_sq (p : Round) :
    p.val.1.1^2 + p.val.1.2^2 + (p.val.2-1)^2 = 2*(1-p.val.2) := by
  have q := p.prop
  unfold squares at q
  linarith

variable (p : Round) (a : p ≠ north)

def flip (p : Round) (x : Space) := step p x (offset p x / (1 - p.val.2))

include a in
theorem offset_flip (x : Space) : offset p (flip p x) = -offset p x := by
  have b := mt (pole_iff p).mp a
  let t := offset p x / (1 - p.val.2)
  calc
    _ = offset p x - t * (p.val.1.1^2 + p.val.1.2^2 + (p.val.2-1)^2) := by
      change offset p (step p x t) = _
      unfold offset step
      ring
    _ = _ := by rw [length_sq];unfold t;field_simp;ring

include a in
theorem flip_twice (x : Space) : flip p (flip p x) = x := by
  rw [flip,offset_flip p a,flip]
  apply Prod.ext
  · apply Prod.ext <;> simp only [step] <;> ring
  simp only [step]
  ring

include a in
theorem flip_length (x : Space) : squares (flip p x) = squares x := by
  have b := mt (pole_iff p).mp a
  let t := offset p x / (1 - p.val.2)
  calc
    _ = squares x + t * (t * (p.val.1.1^2 + p.val.1.2^2 + (p.val.2-1)^2) - 2*offset p x) := by
      change squares (step p x t) = _
      unfold offset squares step
      ring
    _ = _ := by rw [length_sq];unfold t;field_simp;ring

theorem to_north (p : Round) : ∃ e : Round ≃ₜ Round, e p = north := by
  by_cases a : p = north
  · exact ⟨Homeomorph.refl _,a⟩
  let f (x : Round) : Round := ⟨flip p x.val,(flip_length p a _).trans x.prop⟩
  have c : Continuous f := by
    apply Continuous.subtype_mk
    unfold flip step offset
    fun_prop (disch := exact mt (pole_iff p).mp a)
  have i : Function.Involutive f := fun x => Subtype.ext (flip_twice p a x.val)
  refine ⟨⟨⟨f,f,i,i⟩,c,c⟩,Subtype.ext ?_⟩
  have e : offset p p.val = 1 - p.val.2 := by
    have t := p.prop
    unfold squares at t
    unfold offset
    nlinarith
  change flip p p.val = ((0,0),1)
  simp [flip,e,div_self (mt (pole_iff p).mp a),step]

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
