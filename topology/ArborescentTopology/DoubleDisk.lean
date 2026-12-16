import ArborescentTopology.FiniteCovers

/-!
# Doubling the angle in a transverse disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

theorem angle_pair (a b : Angle) : a+a = b+b ↔ a=b ∨ a=b+phase 1 := by
  have t : a+a = b+b ↔ -(a-b) = a-b := by
    rw [neg_eq_iff_add_eq_zero,← sub_eq_zero (a := a+a)]
    have u : a+a-(b+b) = a-b+(a-b) := by abel
    rw [u]
  have z : halfPoint false = 0 := rfl
  have o : halfPoint true = phase 1 := rfl
  rw [t,phase_fixed]
  constructor
  · rintro ⟨i,k⟩
    cases i
    · rw [z] at k
      exact .inl (sub_eq_zero.mp k)
    rw [o] at k
    exact .inr (sub_eq_iff_eq_add'.mp k)
  rintro (k|k)
  · exact ⟨false,by rw [z,k,sub_self]⟩
  exact ⟨true,by rw [o,k,add_sub_cancel_left]⟩

theorem angle_onto (a : Angle) : ∃ b, b+b = a := by
  obtain ⟨v,rfl⟩ := phase_quotient.surjective a
  exact ⟨phase (v/2),congrArg phase (show v/2+v/2=v by ring)⟩

def radialDisk (z : I × Angle) := contract z.1 (rim z.2)

theorem radialDisk_onto : Function.Surjective radialDisk := by
  intro d
  obtain ⟨⟨⟨r,_⟩,a⟩,t⟩ := polar_onto (d,0)
  exact ⟨(r,a),congrArg (fun z : Block => z.1) t⟩

theorem radialDisk_continuous : Continuous radialDisk :=
  contract_continuous.comp (continuous_fst.prodMk (rim_continuous.comp continuous_snd))

theorem radialDisk_eq {r s : I} {a b : Angle} :
    radialDisk (r,a) = radialDisk (s,b) ↔ r=s ∧ (s=0 ∨ a=b) := by
  constructor
  · intro e
    by_cases h : s = 0
    · have t : polar ((r,0),a) = polar ((s,0),b) := Prod.ext e rfl
      have j := congrArg (fun z : Block => SumBall.norm z.1.val) t
      exact ⟨Subtype.ext ((polar_radius _).symm.trans (j.trans (polar_radius _))),.inl h⟩
    have t : polar ((r,0),a) = polar ((s,0),b) := Prod.ext e rfl
    obtain ⟨m,n⟩ := Prod.mk.inj (polar_unique (lt_of_le_of_ne bot_le (Ne.symm h)) t)
    exact ⟨(Prod.mk.inj m).1,.inr n⟩
  rintro ⟨rfl,h|rfl⟩
  · exact Subtype.ext (by simp [radialDisk,h,contract])
  rfl

def twice (z : I × Angle) := (z.1,z.2+z.2)

theorem double_factors : Function.FactorsThrough (radialDisk ∘ twice) radialDisk := by
  rintro ⟨r,a⟩ ⟨s,b⟩ e
  obtain ⟨i,j⟩ := radialDisk_eq.mp e
  exact radialDisk_eq.mpr ⟨i,j.imp_right fun t => congrArg (fun x => x+x) t⟩

def doubleDisk : Diamond → Diamond := Function.extend radialDisk (radialDisk ∘ twice) id

theorem double_apply (r : I) (a : Angle) :
    doubleDisk (radialDisk (r,a)) = radialDisk (r,a+a) :=
  congrFun (double_factors.extend_comp id) (r,a)

theorem double_continuous : Continuous doubleDisk := by
  have j := radialDisk_continuous.isClosedMap.isQuotientMap radialDisk_continuous radialDisk_onto
  rw [j.continuous_iff,doubleDisk,double_factors.extend_comp]
  exact radialDisk_continuous.comp (by unfold twice;fun_prop)

theorem double_onto : Function.Surjective doubleDisk := by
  intro d
  obtain ⟨⟨r,a⟩,rfl⟩ := radialDisk_onto d
  obtain ⟨b,rfl⟩ := angle_onto a
  exact ⟨_,double_apply r b⟩

theorem double_norm (d : Diamond) : SumBall.norm (doubleDisk d).val = SumBall.norm d.val := by
  obtain ⟨⟨r,a⟩,rfl⟩ := radialDisk_onto d
  rw [double_apply]
  exact (polar_radius ((r,0),a+a)).trans (polar_radius ((r,0),a)).symm

theorem double_eq (d e : Diamond) :
    doubleDisk d = doubleDisk e ↔ d=e ∨ d=oppositeDisk e := by
  obtain ⟨⟨r,a⟩,rfl⟩ := radialDisk_onto d
  obtain ⟨⟨s,b⟩,rfl⟩ := radialDisk_onto e
  have v : radialDisk (s,b+phase 1) = oppositeDisk (radialDisk (s,b)) :=
    congrArg Prod.fst (polar_flip ((s,0),b))
  rw [double_apply,double_apply,← v,radialDisk_eq,radialDisk_eq,radialDisk_eq,angle_pair]
  tauto

end Jones.Arborescent.Pillow.Geometry.Comparison
