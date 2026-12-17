import ArborescentTopology.PoleThree

/-!
# Stereographic charts of the punctured three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

def base (u : Space) := u.1.1^2 + u.1.2^2 + u.2^2 + 1

theorem base_pos (u : Space) : 0 < base u := by unfold base;positivity

def embedPt (u : Space) : RoundThree :=
  ⟨(((2*u.1.1/base u,2*u.1.2/base u), 2*u.2/base u),1-2/base u),by
    rw [round_iff]
    simp only [squares]
    have := (base_pos u).ne'
    field_simp
    unfold base
    ring⟩

theorem embed_ne (u : Space) : embedPt u ≠ north := by
  rw [ne_eq,← pole_iff]
  simp [embedPt,(base_pos u).ne']

def projectPt (x : RoundThree) : Space :=
  ((x.val.1.1.1 / (1 - x.val.2),x.val.1.1.2 / (1 - x.val.2)),x.val.1.2 / (1 - x.val.2))

theorem project_embed (u) : projectPt (embedPt u) = u := by
  have := (base_pos u).ne'
  apply Prod.ext <;> (try apply Prod.ext) <;> simp [projectPt,embedPt] <;> field_simp

theorem embed_project (x) (h : x ≠ north) : embedPt (projectPt x) = x := by
  have b := mt (pole_iff x).mp h
  have d : base (projectPt x) = 2/(1 - x.val.2) := by
    have := (round_iff _).mp x.prop
    unfold squares at this
    simp only [base,projectPt]
    field_simp
    linarith
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext <;> (try apply Prod.ext) <;> simp only [embedPt,d] <;> simp only [projectPt] <;> field_simp
  simp only [embedPt,d]
  field_simp
  ring

def chart : Space ≃ₜ {x : RoundThree // x ≠ north} where
  toFun x := ⟨_,embed_ne x⟩
  invFun x := projectPt x.val
  left_inv := project_embed
  right_inv x := Subtype.ext (embed_project _ x.prop)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have c : Continuous base := by unfold base;fun_prop
    fun_prop (disch := exact fun x => (base_pos x).ne')
  continuous_invFun := by
    unfold projectPt
    fun_prop (disch := exact fun x => mt (pole_iff _).mp x.prop)

abbrev Away (p : RoundThree) := {x : RoundThree // x ≠ p}

theorem flat_chart (p : RoundThree) : Nonempty (Space ≃ₜ Away p) := by
  obtain ⟨e,h⟩ := to_north p
  let a := e
  have u (x) : a x ≠ north ↔ x ≠ p := by
    rw [← show a p = north from h,ne_eq,a.injective.eq_iff]
  exact ⟨chart.trans (a.subtype (fun x => (u x).symm)).symm⟩

def flat (p : RoundThree) := (flat_chart p).some

end Jones.Arborescent.Pillow.Geometry.Brown
