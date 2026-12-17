import ArborescentTopology.SlopeProjection

/-!
# Lifting positive homogeneous bijections to an isotopy of the unit three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

structure Change (f : Four → Four) : Prop where
  scale : Homogeneous f
  bij : Function.Bijective f

variable {f : Four → Four}

theorem Change.nz (h : Change f) (p : RoundThree) : f p.val ≠ 0 :=
  fun l => Measure.nonzero p (h.bij.1 (l.trans h.scale.zero.symm))

def move (h : Change f) (p : RoundThree) : RoundThree :=
  euclidean.normalize (f p.val) (h.nz p)

theorem norm_scale (h : x ≠ 0) : ∃ t : ℝ, 0 < t ∧
    (euclidean.normalize x h).val = dilate t x :=
  ⟨_,inv_pos.mpr (euclidean.positive _ h),rfl⟩

theorem unique {p q : RoundThree} (h : 0 < a) (l : 0 < b)
    (e : dilate a p.val = dilate b q.val) : p = q := by
  have k := congrArg euclidean.length e
  rw [euclidean.mul _ h.le,euclidean.mul _ l.le,p.prop,q.prop,mul_one,mul_one] at k
  subst b
  have v := congrArg (dilate a⁻¹) e
  rw [dilate_mul,dilate_mul,inv_mul_cancel₀ h.ne',dilate_one,dilate_one] at v
  exact Subtype.ext v

theorem Change.inj (h : Change f) : Function.Injective (move h) := by
  intro p q e
  obtain ⟨a,k,m⟩ := norm_scale (h.nz p)
  obtain ⟨b,l,n⟩ := norm_scale (h.nz q)
  have w := congrArg Subtype.val e
  unfold move at w
  rw [m,n,← h.scale a k.le,← h.scale b l.le] at w
  exact unique k l (h.bij.1 w)

theorem Change.onto (h : Change f) : Function.Surjective (move h) := by
  intro q
  obtain ⟨x,e⟩ := h.bij.2 q.val
  have d : x ≠ 0 := by intro j; exact Measure.nonzero q (e.symm.trans (j ▸ h.scale.zero))
  let p := euclidean.normalize x d
  obtain ⟨a,k,m⟩ := norm_scale d
  obtain ⟨b,l,n⟩ := norm_scale (h.nz p)
  change p.val = _ at m
  conv_rhs at n => rw [m,h.scale a k.le,e,dilate_mul]
  exact ⟨p,unique one_pos (mul_pos l k) ((dilate_one _).trans n)⟩

theorem motion {F : I → Four → Four} (h : ∀ t, Change (F t))
    (v : Continuous (Function.uncurry F)) (a : ∀ x, F 0 x = x) (K : Set RoundThree) :
    Ambient K (move (h 1) '' K) := by
  have : CompactSpace RoundThree := round.surjective.compactSpace round.continuous
  have t := euclidean.continuous_normalize
    (v.comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd
      (X:=I) (Y:=RoundThree))))) (fun p => (h p.1).nz p.2)
  obtain ⟨H,m⟩ := Isotopy.of_compact (fun i => move (h i)) t
    (fun i => ⟨(h i).inj,(h i).onto⟩)
  refine ⟨H,fun x => ?_,by rw [show ⇑(H.atTime 1) = move (h 1) from funext (m 1)]⟩
  rw [m]
  apply Subtype.ext
  change dilate (euclidean.length (F 0 x.val))⁻¹ (F 0 x.val) = x.val
  rw [a,x.prop,inv_one,dilate_one]

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
