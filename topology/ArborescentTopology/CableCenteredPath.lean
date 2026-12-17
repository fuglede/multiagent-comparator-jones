import ArborescentTopology.CableCentered

/-!
# The degree of the normal direction determines the centered cable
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

open Winding

variable {F : Angle → Angle} {n : ℤ}

def relax (n : ℤ) (g : Angle → ℝ) (i : I) (z : Angle) :=
  phase ((1-i.val)*g z) + n • z

theorem relax_cont (n) {g : Angle → ℝ} (p : Continuous g) :
    Continuous (Function.uncurry (relax n g)) :=
  (phase_quotient.continuous.comp ((continuous_const.sub continuous_fst.subtype_val).mul
    (p.comp continuous_snd))).add (continuous_snd.zsmul n)

theorem offset_joint {s : I → ℝ} {w : I → Angle → Angle}
    (p : Continuous s) (g : Continuous (Function.uncurry w)) :
    Continuous (Function.uncurry fun i => offset (s i) (w i)) :=
  shell_cont.comp ((p.comp continuous_fst).prodMk (continuous_snd.prodMk g))

theorem Frame.centered (A : Frame) (p : SameClass F (fun z => n • z)) (k : 0 < r) :
    Deforms (A.place ∘ Cabling.centered r F) ((A.twist n).twin r) := by
  obtain ⟨g,c,e⟩ := p
  let s (i : I) := -(1-i.val)*r
  let U (i : I) := offset (s i) (relax n g i)
  let V (i : I) := offset r (relax n g i)
  have f : relax n g 0 = F := by funext z; simp [relax,e]
  have u : relax n g 1 = fun z => n • z := by funext z; simp [relax,phase]
  have a : ∀ i, s i ≠ r := fun i =>
    (show s i ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr i.prop.2)) k.le).trans_lt k |>.ne
  refine ⟨fun i => A.place ∘ linkMap (U i) (V i),
    ⟨A.embedding.continuous.comp (linkMap_both
      (offset_joint (s:=s) (by unfold s;fun_prop) (relax_cont n c))
      (offset_joint continuous_const (relax_cont n c))),
      fun i => A.embedding.injective.comp (linkMap_inj (offset_injective ..)
        (offset_injective ..) (disjoint_offset (a i) _))⟩,?_,?_⟩
  · simp [Cabling.centered,U,V,s,f]
  have b : U 1 = core := by
    funext z
    simp [U,s,offset,shell_zero]
  have d : V 1 = turn n ∘ sideCurve r := by rw [offset_angle k];exact congrArg (offset r) u
  change A.place ∘ linkMap (U 1) (V 1) = _
  rw [b,d,linkMap_comp,twin,axis]
  have l : (A.twist n).place ∘ core = A.place ∘ core :=
    funext fun z => congrArg A.place (turn_core n z)
  rw [l]
  rfl

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
