import ArborescentTopology.TorusCover

/-!
# The meridian disk of the solid torus and its reflection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open SumBall

/-- Two halves of a meridian disk. On the common diameter r=0 the
sign is forgotten, and at r=1 the longitudinal parameter s disappears. -/
def meridian (b : Bool) (s r : I) : Diamond :=
  ⟨(sign b * (2*r), (2*(s:ℝ)-1)*(1-r)),by
    have a : |2 * (s : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [s.prop.1],by linarith [s.prop.2]⟩
    have d : |sign b| = 1 := by cases b <;> simp [sign]
    have e : 0 ≤ 1-(r:ℝ) := sub_nonneg.mpr r.prop.2
    rw [abs_mul,d,one_mul,abs_of_nonneg (by linarith [r.prop.1] : 0 ≤ 2*(r:ℝ)),
      abs_mul,abs_of_nonneg e]
    linarith [mul_le_of_le_one_left e a]⟩

theorem meridian_continuous (b : Bool) :
    Continuous (fun z : I × I => meridian b z.1 z.2) := by
  apply Continuous.subtype_mk
  fun_prop

theorem meridian_eq {b c : Bool} {s r t u : I} :
    meridian b s r = meridian c t u ↔ r = u ∧ (s = t ∨ r = 1) ∧ (b = c ∨ r = 0) := by
  simp only [meridian,Subtype.ext_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨e,f⟩
    have p : (r:ℝ) = u ∧ (b = c ∨ (r:ℝ) = 0) := by
      cases b <;> cases c <;> simp [sign] at e ⊢ <;> grind [r.prop.1,u.prop.1]
    rw [← p.1] at f
    refine ⟨p.1,?_,p.2⟩
    rcases mul_eq_mul_right_iff.mp f with d|d
    · exact .inl (by linarith)
    · exact .inr (by change (r:ℝ) = 1;linarith)
  · rintro ⟨e,f,g⟩
    rw [← e]
    rcases f with f|f <;> rcases g with g|g <;> simp [f,g]
    change (r:ℝ) = 1 at f
    change (r:ℝ) = 0 at g
    exfalso;linarith

theorem meridian_onto (d : Diamond) : ∃ b s r, meridian b s r = d := by
  obtain ⟨⟨x,y⟩,h⟩ := d
  change |x|+2*|y| ≤ 2 at h
  let r : I := ⟨|x|/2, by constructor <;> linarith [abs_nonneg x,abs_nonneg y]⟩
  have b : ∃ b, sign b * (2*(r:ℝ)) = x := by
    rcases le_total 0 x with e|e
    · exact ⟨true,by simp [sign,r,abs_of_nonneg e];ring⟩
    · exact ⟨false,by simp [sign,r,abs_of_nonpos e];ring⟩
  obtain ⟨b,e⟩ := b
  have v : |y| ≤ 1 - (r:ℝ) := by change _ ≤ 1 - |x|/2;linarith
  suffices ∃ s : I, (2*(s:ℝ)-1)*(1-r) = y by
    obtain ⟨s,w⟩ := this
    exact ⟨b,s,r,Subtype.ext (Prod.ext e w)⟩
  rcases r.prop.2.eq_or_lt with k|k
  · have z := abs_eq_zero.mp (show |y| = 0 by linarith [abs_nonneg y])
    exact ⟨0,by simp [k,z]⟩
  have u := sub_pos.mpr k
  have m : |y/(1-(r:ℝ))| ≤ 1 := by
    rw [abs_div,abs_of_pos u,div_le_iff₀ u,one_mul]
    exact v
  obtain ⟨l,w⟩ := abs_le.mp m
  refine ⟨⟨(y/(1-(r:ℝ))+1)/2,by constructor <;> linarith⟩,?_⟩
  dsimp only
  rw [show 2*((y/(1-(r:ℝ))+1)/2)-1 = y/(1-r) by ring]
  exact div_mul_cancel₀ _ u.ne'

def reverseDisk (d : Diamond) : Diamond :=
  ⟨(-d.val.1,d.val.2),by rw [abs_neg];exact d.prop⟩

theorem reverse_meridian (b s r) : reverseDisk (meridian b s r) = meridian (!b) s r := by
  apply Subtype.ext
  cases b <;> simp [sign,meridian,reverseDisk]

theorem meridian_boundary (b : Bool) (s r : I) :
    norm (meridian b s r).val = 1 ↔ s = 0 ∨ s = 1 ∨ r = 1 := by
  have d : |sign b| = 1 := by cases b <;> simp [sign]
  have e := sub_nonneg.mpr r.prop.2
  simp only [meridian,norm,abs_mul,d,one_mul,
    abs_of_nonneg (by linarith [r.prop.1] : 0 ≤ 2*(r:ℝ)),abs_of_nonneg e]
  constructor
  · intro h
    have f : |2*(s:ℝ)-1| * (1-(r:ℝ)) = 1 * (1-(r:ℝ)) := by linarith
    rcases mul_eq_mul_right_iff.mp f with a|a
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp a with a|a
      · exact .inr (.inl (Subtype.ext (by change (s:ℝ) = 1;linarith)))
      · exact .inl (Subtype.ext (by change (s:ℝ) = 0;linarith))
    · exact .inr (.inr (Subtype.ext (by change (r:ℝ) = 1;linarith)))
  · rintro (rfl|rfl|rfl) <;> norm_num <;> ring

end Jones.Arborescent.Pillow.Geometry.Branched
