import ArborescentTopology.Solid

/-!
# The meridian parameter on the two ends of the tangle ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open SumBall
attribute [local instance] two_pos

def theta (b i : Bool) (r : I) := turnAngle b (phase (position i r))

theorem theta_neg (b i r) : -theta b i r = theta (!b) i r := by
  cases b <;> simp [theta,turnAngle]

theorem theta_onto (a : Angle) : ∃ b i r, theta b i r = a := by
  obtain ⟨v,rfl⟩ := phase_quotient.surjective a
  obtain ⟨k,l,w⟩ := period_reduce v
  have t : ∃ b : Bool, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ turnAngle b (phase u) = phase v := by
    rcases le_total 0 (v-2*k) with h|h
    · exact ⟨true,_,h,w,phase_iff.mpr ⟨-k,by push_cast;ring⟩⟩
    refine ⟨false,-(v-2*k),by linarith,by linarith,?_⟩
    change phase (-(-(v-2*k))) = phase v
    exact phase_iff.mpr ⟨-k,by push_cast;ring⟩
  obtain ⟨b,u,p,q,d⟩ := t
  obtain ⟨i,r,f⟩ : ∃ i : Bool, ∃ r : I, position i r = u := by
    rcases le_total (2*u) 1 with h|h
    · exact ⟨false,⟨2*u,by constructor <;> linarith⟩,by simp [position]⟩
    · exact ⟨true,⟨2*(1-u),by constructor <;> linarith⟩,by simp [position]⟩
  exact ⟨b,i,r,by rw [theta,f,d]⟩

private theorem same {x y : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    phase x = phase y ↔ x = y := by
  refine ⟨fun h => ?_,fun h => congrArg phase h⟩
  obtain ⟨k,e⟩ := phase_iff.mp h
  have l : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have w : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  rw [show k = 0 by omega] at e
  simpa using e

private theorem opposite {x y : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    -phase x = phase y ↔ x = y ∧ (x = 0 ∨ x = 1) := by
  change phase (-x) = phase y ↔ _
  rw [phase_iff]
  constructor
  · rintro ⟨k,e⟩
    have l : (-1:ℤ) ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith)
    have w : k ≤ 0 := by exact_mod_cast (show (k:ℝ) ≤ 0 by linarith)
    rcases (show k = 0 ∨ k = -1 by omega) with rfl|rfl <;> norm_num at e
    · exact ⟨by linarith,Or.inl (by linarith)⟩
    · exact ⟨by linarith,Or.inr (by linarith)⟩
  rintro ⟨rfl,rfl|rfl⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨-1,by norm_num⟩

theorem theta_eq {b c i j : Bool} {r u : I} :
    theta b i r = theta c j u ↔ r = u ∧ (i = j ∨ r = 1) ∧ (b = c ∨ r = 0) := by
  have f (i : Bool) (r : I) : 0 ≤ position i r ∧ position i r ≤ 1 := by
    cases i <;> simp only [position,Bool.false_eq_true,ite_true,ite_false] <;>
      constructor <;> linarith [r.prop.1,r.prop.2]
  have e := same (f i r).1 (f i r).2 (f j u).1 (f j u).2
  have d := opposite (f i r).1 (f i r).2 (f j u).1 (f j u).2
  have t : position i r = position j u ↔ r = u ∧ (i = j ∨ r = 1) := by
    simp only [position,Subtype.ext_iff]
    have a : ((1:I):ℝ) = 1 := rfl
    grind [r.prop.1,r.prop.2,u.prop.1,u.prop.2]
  have g : position i r = 0 ∨ position i r = 1 ↔ r = 0 := by
    simp only [position,Subtype.ext_iff]
    have a : ((0:I):ℝ) = 0 := rfl
    grind [r.prop.1,r.prop.2]
  rw [t] at e
  rw [t,g] at d
  cases b <;> cases c <;> simp [theta,turnAngle,← neg_eq_iff_eq_neg,e,d,and_assoc]

abbrev RimCoord := (Bool × Bool) × I

def atAngle (z : RimCoord) := theta z.1.1 z.1.2 z.2
def atRim (z : RimCoord) := meridian z.1.1 (bit z.1.2) z.2

theorem atAngle_quotient : IsQuotientMap atAngle := by
  apply IsQuotientMap.of_surjective_continuous
  · intro a
    obtain ⟨b,i,r,t⟩ := theta_onto a
    exact ⟨((b,i),r),t⟩
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨b,i⟩
  have v := phase_quotient.continuous.comp
    (show Continuous (fun r : I => position i r) by
      cases i <;> simp [position] <;> fun_prop)
  cases b
  · exact v.neg
  exact v

theorem rim_coord (v w : RimCoord) : atAngle v = atAngle w ↔ atRim v = atRim w := by
  have k (i j) : bit i = bit j ↔ i = j := by cases i <;> cases j <;> simp [bit]
  rw [atRim,atRim,meridian_eq,k]
  exact theta_eq

def rim : Angle → Diamond := atRim ∘ Function.surjInv atAngle_quotient.surjective

theorem rim_apply (b i r) : rim (theta b i r) = meridian b (bit i) r :=
  (rim_coord _ ((b,i),r)).mp (Function.rightInverse_surjInv atAngle_quotient.surjective _)

theorem rim_continuous : Continuous rim := by
  apply atAngle_quotient.continuous_iff.mpr
  rw [show rim ∘ atAngle = atRim from funext (fun z => rim_apply z.1.1 z.1.2 z.2)]
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨b,i⟩
  exact (meridian_continuous b).comp
    (show Continuous (fun r : I => (bit i,r)) from continuous_const.prodMk continuous_id)

theorem rim_injective : Function.Injective rim := by
  intro a c h
  obtain ⟨b,i,r,rfl⟩ := theta_onto a
  obtain ⟨d,j,u,rfl⟩ := theta_onto c
  rw [rim_apply,rim_apply] at h
  exact (rim_coord ((b,i),r) ((d,j),u)).mpr h

theorem rim_boundary (d : Diamond) : norm d.val = 1 ↔ ∃ a, rim a = d := by
  constructor
  · obtain ⟨b,s,r,rfl⟩ := meridian_onto d
    rw [meridian_boundary]
    rintro (rfl|rfl|rfl)
    · exact ⟨_,rim_apply b false r⟩
    · exact ⟨_,rim_apply b true r⟩
    · exact ⟨_,(rim_apply b true 1).trans
        (meridian_eq.mpr ⟨rfl,Or.inr rfl,Or.inl rfl⟩)⟩
  rintro ⟨a,rfl⟩
  obtain ⟨b,i,r,rfl⟩ := theta_onto a
  rw [rim_apply,meridian_boundary]
  cases i <;> simp [bit]

theorem rim_neg (a) : rim (-a) = reverseDisk (rim a) := by
  obtain ⟨b,i,r,rfl⟩ := theta_onto a
  rw [theta_neg,rim_apply,rim_apply,reverse_meridian]

end Jones.Arborescent.Pillow.Geometry.Branched
