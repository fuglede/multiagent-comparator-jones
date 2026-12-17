import ArborescentTopology.CableAvoid

/-!
# Transport across a change of tubular coordinates using one circle on the positive side
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

structure Transition (U : Set Normal) (e : Angle ≃ₜ Angle) (f : Normal → Normal) : Prop where
  cont : ContinuousOn f U
  inj : InjOn f U
  contains : ∀ z, core z ∈ U
  fixes : ∀ z, f (core z) = core (e z)

def Room (U : Set Normal) (r : ℝ) := ∀ t ∈ Icc 0 r, ∀ z, sideCurve t z ∈ U

def Reaches (U : Set Normal) (r : ℝ) (f : Normal → Normal) :=
  ∃ a : Angle → Normal, Curves (U ∩ punctured) (sideCurve r) a ∧ ∀ z, 0 < (f (a z)).2.1

theorem Room.collapse (g : Room U r) (k : 0 < r) : Curves U (sideCurve r) core := by
  refine ⟨fun i => sideCurve ((1-i.val)*r),?_,fun _ _ _ l => congrArg Prod.fst l,?_,?_,?_⟩
  · change Continuous (fun z : I × Angle => (z.2,(1-z.1.val)*r,(0:ℝ)))
    fun_prop
  · intro i z
    exact g _ ⟨mul_nonneg (sub_nonneg.mpr i.prop.2) k.le,
      mul_le_of_le_one_left k.le (sub_le_self 1 i.prop.1)⟩ z
  · simp
  simp
  rfl

theorem Transition.off (p : Transition U e f) : MapsTo f (U ∩ punctured) punctured := by
  intro x t
  rintro ⟨z,l⟩
  obtain ⟨z,rfl⟩ := e.surjective z
  exact t.2 ⟨z,p.inj (p.contains z) t.1 ((p.fixes _).trans l)⟩

theorem Transition.parallel (p : Transition U e f) (g : Room U r) (k : 0 < r)
    (t : Reaches U r f) (w : 0 < s) :
    Curves punctured (f ∘ sideCurve r) (sideCurve s ∘ e) := by
  obtain ⟨a,h,l⟩ := t
  have b := h.map (p.cont.mono inter_subset_left) (p.inj.mono inter_subset_left) p.off
  have v := ((h.symm.mono inter_subset_left).trans (g.collapse k)).map
    p.cont p.inj (mapsTo_univ _ _)
  rw [show f ∘ core = core ∘ e from funext p.fixes] at v
  exact b.trans (v.avoid l w)

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
