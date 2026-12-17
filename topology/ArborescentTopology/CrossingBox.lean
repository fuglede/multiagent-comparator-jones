import ArborescentTopology.CrossingHeight

/-!
# Visibility in a small box between the two strands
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

def splitAt (F : Frame P x y) (i : Bool) (z : Space) :=
  ∀ s, z.1 = LocalCrossing.axis i s → 0 < sign i * (z.2 - altitude (F.f i s).val)

theorem split_open (F : Frame P x y) (i : Bool) : IsOpen {z | splitAt F i z} := by
  let L := {w : Space × I | w.1.1 = LocalCrossing.axis i w.2}
  let H := {w : Space × I | sign i * (w.1.2 - altitude (F.f i w.2).val) ≤ 0}
  have j : IsClosed L := by
    have d : Continuous (LocalCrossing.axis i) := by
      unfold LocalCrossing.axis LocalCrossing.coord
      split <;> fun_prop
    exact isClosed_eq (continuous_fst.comp continuous_fst) (d.comp continuous_snd)
  have v : IsClosed H := by
    have k : Continuous (fun w : Space × I => altitude (F.f i w.2).val) :=
      P.altitude_cont.domRestrict.comp ((F.cont i).comp continuous_snd)
    exact isClosed_le (continuous_const.mul
      ((continuous_snd.comp continuous_fst).sub k)) continuous_const
  have b : {z | splitAt F i z} = (Prod.fst '' (L ∩ H))ᶜ := by
    ext z
    constructor
    · rintro k ⟨⟨_,s⟩,⟨p,q⟩,rfl⟩
      exact (k s p).not_ge q
    exact fun k s p => lt_of_not_ge fun q => k ⟨(z,s),⟨p,q⟩,rfl⟩
  rw [b]
  exact (isClosedMap_fst_of_compactSpace _ (j.inter v)).isOpen_compl

structure Middle (F : Frame P x y) (z : Space) : Prop where
  valid : F.Valid z.1
  first : |z.1.1| < 1
  second : |z.1.2| < 1
  levels : ∀ i, splitAt F i z

variable {z : Space}

theorem middle_near (F : Frame P x y) (e : Angle ≃ₜ K)
    (l : altitude y.val < t) (u : t < altitude x.val) :
    ∀ᶠ z in 𝓝 ((0,t) : Space), Middle F z := by
  have v : ∀ᶠ z in 𝓝 ((0,t) : Space), F.Valid z.1 :=
    continuousAt_fst.eventually (F.valid e (fun h => by rw [h] at u;exact lt_asymm l u))
  have a : ∀ᶠ z in 𝓝 ((0,t) : Space), |z.1.1| < 1 :=
    (continuousAt_fst.comp continuousAt_fst).abs.eventually (gt_mem_nhds (by simp))
  have b : ∀ᶠ z in 𝓝 ((0,t) : Space), |z.1.2| < 1 :=
    (continuousAt_snd.comp continuousAt_fst).abs.eventually (gt_mem_nhds (by simp))
  have k (i) : ∀ᶠ z in 𝓝 ((0,t) : Space), splitAt F i z := by
    apply (split_open F i).mem_nhds
    intro s h
    obtain rfl : s = half := axis_inj i (h.symm.trans (axis_half _).symm)
    cases i <;> simp [F.first,F.second,sign,l,u]
  filter_upwards [v,a,b,k false,k true] with z h r s g w
  exact ⟨h,r,s,by rintro (_|_);exact g;exact w⟩

theorem Middle.away (h : Middle F z) : boxMap F z ∉ K := by
  intro v
  let w : K := ⟨_,v⟩
  have q : P.project w = F.put z.1 := double_square.choose.injective
    (Subtype.ext ((P.project_view w).trans (view_at _ _)))
  obtain ⟨i,s,j,k⟩ := (h.valid.2.2 w).mp q
  have m := h.levels i s k
  rw [← j,show altitude w.val = z.2 from altitude_at _ _,sub_self,mul_zero] at m
  exact lt_irrefl _ m

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
