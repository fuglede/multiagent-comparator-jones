import ArborescentTopology.CableUnit

/-!
# Continuous real differences of angular coordinates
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

open Winding

variable {u v w y : X → Angle}

def SameClass (u v : X → Angle) :=
  ∃ g : X → ℝ, Continuous g ∧ ∀ x, phase (g x) = u x - v x

theorem SameClass.refl (u : X → Angle) : SameClass u u :=
  ⟨fun _ => 0,continuous_const,fun _ => (sub_self _).symm⟩

theorem SameClass.symm (p : SameClass u v) : SameClass v u := by
  obtain ⟨f,c,g⟩ := p
  refine ⟨fun x => -f x,c.neg,fun x => ?_⟩
  change -phase (f x) = _
  rw [g,neg_sub]

theorem SameClass.trans (p : SameClass u v) (q : SameClass v w) : SameClass u w := by
  obtain ⟨f,c,g⟩ := p
  obtain ⟨k,d,l⟩ := q
  refine ⟨f+k,c.add d,fun x => ?_⟩
  change phase (f x) + phase (k x) = _
  rw [g,l]
  abel

theorem SameClass.add (p : SameClass u v) (q : SameClass w y) :
    SameClass (u + w) (v + y) := by
  obtain ⟨f,c,g⟩ := p
  obtain ⟨k,d,l⟩ := q
  refine ⟨f+k,c.add d,fun x => ?_⟩
  change phase (f x) + phase (k x) = (u x + w x) - (v x + y x)
  rw [g,l]
  abel

theorem SameClass.smul (p : SameClass u v) (n : ℤ) :
    SameClass (n • u) (n • v) := by
  obtain ⟨f,c,g⟩ := p
  refine ⟨fun x => n • f x,c.zsmul n,fun x => ?_⟩
  change phaseMap (n • f x) = n • u x - n • v x
  rw [map_zsmul,← smul_sub,← g]
  rfl

theorem SameClass.pre (p : SameClass u v) {a : Y → X} (q : Continuous a) :
    SameClass (u ∘ a) (v ∘ a) := by
  obtain ⟨f,c,g⟩ := p
  exact ⟨_,c.comp q,fun _ => g _⟩

theorem SameClass.homotopy (H : I × X → Angle) (p : Continuous H)
    (a : ∀ x, H (0,x) = u x) (b : ∀ x, H (1,x) = v x) :
    SameClass u v := by
  let k : C(I × X,Angle) :=
    ⟨fun z => H (0,z.2) - H z,(p.comp (continuous_const.prodMk continuous_snd)).sub p⟩
  have t (x : X) : k (0,x) = phase ((ContinuousMap.const X (0:ℝ)) x) := sub_self _
  let f := circle_cover.liftHomotopy k _ t
  refine ⟨fun x => f (1,x),f.continuous.comp (continuous_const.prodMk continuous_id),fun x => ?_⟩
  have e : phase (f (1,x)) = H (0,x) - H (1,x) :=
    congrFun (circle_cover.liftHomotopy_lifts k _ t) (1,x)
  rw [e,a,b]

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
