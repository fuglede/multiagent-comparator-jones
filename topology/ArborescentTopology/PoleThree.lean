import ArborescentTopology.EuclideanZoom

/-!
# Choosing a point at infinity on the round three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

def north : RoundThree := ⟨(((0,0),0),1),by rw [round_iff];norm_num [squares]⟩

theorem pole_iff (p : RoundThree) : 1 - p.val.2 = 0 ↔ p = north := by
  constructor
  · intro h
    have q := ((round_iff _).mp p.prop)
    unfold squares at q
    rw [← sub_eq_zero.mp h] at q
    refine Subtype.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (sub_eq_zero.mp h).symm)
    all_goals exact sq_eq_zero_iff.mp (by linarith [sq_nonneg p.val.1.1.1,sq_nonneg p.val.1.1.2,sq_nonneg p.val.1.2])
  rintro rfl
  exact sub_self _

def offset (p : RoundThree) (x : Four) :=
  x.1.1.1*p.val.1.1.1 + x.1.1.2*p.val.1.1.2 + x.1.2*p.val.1.2 + x.2*(p.val.2-1)

def step (p : RoundThree) (x : Four) (r : ℝ) : Four :=
  (((x.1.1.1 - r*p.val.1.1.1,x.1.1.2 - r*p.val.1.1.2),x.1.2 - r*p.val.1.2),x.2 - r*(p.val.2-1))

theorem length_sq (p : RoundThree) :
    p.val.1.1.1^2 + p.val.1.1.2^2 + p.val.1.2^2 + (p.val.2-1)^2 = 2*(1-p.val.2) := by
  have q := ((round_iff _).mp p.prop)
  unfold squares at q
  linarith

variable (p : RoundThree) (a : p ≠ north)

def flip (p : RoundThree) (x : Four) := step p x (offset p x / (1 - p.val.2))

include a in
theorem offset_flip (x : Four) : offset p (flip p x) = -offset p x := by
  have b := mt (pole_iff p).mp a
  let t := offset p x / (1 - p.val.2)
  calc
    _ = offset p x - t * (p.val.1.1.1^2 + p.val.1.1.2^2 + p.val.1.2^2 + (p.val.2-1)^2) := by
      change offset p (step p x t) = _
      unfold offset step
      ring
    _ = _ := by rw [length_sq];unfold t;field_simp;ring

include a in
theorem flip_twice (x : Four) : flip p (flip p x) = x := by
  rw [flip,offset_flip p a,flip]
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> simp only [step] <;> ring
    simp only [step]
    ring
  simp only [step]
  ring

def size (x : Four) := squares x.1 + x.2 ^ 2

include a in
theorem flip_length (x : Four) : size (flip p x) = size x := by
  have b := mt (pole_iff p).mp a
  let t := offset p x / (1 - p.val.2)
  calc
    _ = size x + t * (t * (p.val.1.1.1^2 + p.val.1.1.2^2 + p.val.1.2^2 + (p.val.2-1)^2) - 2*offset p x) := by
      change size (step p x t) = _
      unfold offset size squares step
      ring
    _ = _ := by rw [length_sq];unfold t;field_simp;ring

theorem to_north (p : RoundThree) : ∃ e : RoundThree ≃ₜ RoundThree, e p = north := by
  by_cases a : p = north
  · exact ⟨Homeomorph.refl _,a⟩
  let f (x : RoundThree) : RoundThree := ⟨flip p x.val,(round_iff _).mpr ((flip_length p a _).trans ((round_iff _).mp x.prop))⟩
  have c : Continuous f := by
    apply Continuous.subtype_mk
    unfold flip step offset
    fun_prop (disch := exact mt (pole_iff p).mp a)
  have i : Function.Involutive f := fun x => Subtype.ext (flip_twice p a x.val)
  refine ⟨⟨⟨f,f,i,i⟩,c,c⟩,Subtype.ext ?_⟩
  have e : offset p p.val = 1 - p.val.2 := by
    have t := ((round_iff _).mp p.prop)
    unfold squares at t
    unfold offset
    nlinarith
  change flip p p.val = (((0,0),0),1)
  simp [flip,e,div_self (mt (pole_iff p).mp a),step]

end Jones.Arborescent.Pillow.Geometry.Brown
