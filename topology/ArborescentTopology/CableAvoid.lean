import ArborescentTopology.CablePush

/-!
# Replacing a distorted parallel in a half tube by a straight one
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

def sideCurve (r : ℝ) (z : Angle) : Normal := (z,r,0)

variable {a b : Angle → Normal}

theorem Curves.pre {U : Set X} {f g : Angle → X} (h : Curves (X:=X) U f g) (e : Angle ≃ₜ Angle) :
    Curves U (f ∘ e) (g ∘ e) := by
  obtain ⟨F,c,j,v,rfl,rfl⟩ := h
  exact ⟨fun i => F i ∘ e,c.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)),
    fun i => (j i).comp e.injective,fun i z => v i _,rfl,rfl⟩

theorem side_join (t : 0 < r) (u : 0 < s) :
    Curves punctured (sideCurve r) (sideCurve s) := by
  let f (i : I) := (1-i.val)*r+i.val*s
  have p (i) : 0 < f i := by
    rcases i.prop.1.eq_or_lt with h|h
    · simpa [f,← h] using t
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr i.prop.2) t.le) (mul_pos h u)
  refine ⟨fun i => sideCurve (f i),?_,fun _ _ _ e => congrArg Prod.fst e,?_,?_,?_⟩
  · change Continuous (fun z : I × Angle => (z.2,f z.1,(0:ℝ)))
    unfold f
    fun_prop
  · intro i z
    exact (punctured_iff _).mpr (fun e => (p i).ne' (congrArg Prod.fst e))
  · simp [f]
  simp [f]

theorem Curves.avoid {e : Angle ≃ₜ Angle} (h : Curves univ a (core ∘ e))
    (p : ∀ z, 0 < (a z).2.1) (k : 0 < r) :
    Curves punctured a (sideCurve r ∘ e) := by
  have c := (curves_iff.mp h).choose
  obtain ⟨z,_,l⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.snd.fst.continuousOn
  let s := (a z).2.1
  have j : 0 < s := p z
  have q : push s ∘ a = a := funext (fun z => push_fixed (l (mem_univ z)))
  have g : push s ∘ (core ∘ e) = sideCurve (bend s 0) ∘ e := rfl
  have m := h.map (push_cont s).continuousOn (push_inj j).injOn (fun x _ => push_off j x)
  rw [q,g] at m
  exact m.trans ((side_join (bend_pos j 0) k).pre e)

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
