import ArborescentTopology.CablePair

/-!
# Simultaneous changes of parameter on a core and its oppositely oriented pushoff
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

variable {Z : Type} [MetricSpace Z] {k u v : Angle → Z} {A B : Source → Z}

theorem opposite_path {e : Angle ≃ₜ Angle} {b : Bool} (h : CirclePath e (turnBack b)) :
    CirclePath (opposite e) (turnBack b) := by
  obtain ⟨F,c,i,u,v⟩ := h
  refine ⟨fun t x => -F t (-x),(c.comp (continuous_fst.prodMk continuous_snd.neg)).neg,
    fun t => neg_injective.comp ((i t).comp neg_injective),?_,?_⟩
  · funext x
    exact congrArg Neg.neg (congrFun u _)
  funext x
  change -F 1 (-x) = _
  rw [v]
  cases b
  · exact neg_neg _
  exact neg_neg _

theorem simultaneous_cont (e : Angle ≃ₜ Angle) : Continuous (simultaneous e) := by
  apply continuous_prod_of_discrete_left.mpr
  rintro (_|_)
  · exact (continuous_const (y:=false)).prodMk e.continuous
  exact (continuous_const (y:=true)).prodMk (opposite e).continuous

theorem simultaneous_inj (e : Angle ≃ₜ Angle) : Function.Injective (simultaneous e) :=
  byCircle_inj fun b => by cases b; exact e.injective; exact (opposite e).injective

def direction (b : Bool) := relabel (Equiv.refl Bool) (fun _ => b)

theorem simultaneous_change (c : Continuous A) (p : Function.Injective A)
    (e : Angle ≃ₜ Angle) : ∃ b, Deforms (A ∘ simultaneous e) (A ∘ direction b) := by
  obtain ⟨b,h⟩ := circle_path e
  have t (r : Bool) : CirclePath (if r then opposite e else e) (turnBack b) := by
    cases r
    · exact h
    exact opposite_path h
  choose F a j u w using t
  refine ⟨b,fun i => A ∘ byCircle (Equiv.refl Bool) (fun r => F r i),
    ⟨c.comp (byCircle_cont a),fun i => p.comp (byCircle_inj fun r => j r i)⟩,?_,?_⟩
  · simp only [u,simultaneous]
  simp only [w,direction,relabel]

theorem remove_parameter (e : Angle ≃ₜ Angle)
    (h : Deforms A (B ∘ simultaneous e)) (c : Continuous B) (p : Function.Injective B) :
    ∃ b, Deforms A (B ∘ direction b) := by
  obtain ⟨b,k⟩ := simultaneous_change c p e
  exact ⟨b,h.trans k⟩

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
