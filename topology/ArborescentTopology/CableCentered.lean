import ArborescentTopology.CableCriterion

/-!
# Moving the two strands to opposite sides of the core in a tubular chart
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

def offset (r : ℝ) (F : Angle → Angle) (z : Angle) := shell r (z,F z)

def centered (r : ℝ) (F : Angle → Angle) :=
  linkMap (offset (-r) F) (offset r F)

theorem offset_injective (r F) : Function.Injective (offset r F) := by
  intro x y g
  exact congrArg Prod.fst g

theorem disjoint_offset (h : s ≠ r) (F : Angle → Angle) (z) :
    offset r F z ∉ range (offset s F) := by
  rintro ⟨w,e⟩
  have t : w = z := congrArg Prod.fst e
  subst w
  let v := vector (F z+east)
  have a : s/2*v.1 = r/2*v.1 := congrArg (fun x : Normal => x.2.1) e
  have b : s/2*v.2 = r/2*v.2 := congrArg (fun x : Normal => x.2.2) e
  have k : s / 2 ≠ r / 2 := by intro d; apply h; linarith
  have l (y : ℝ) (t : s/2*y = r/2*y) : y = 0 := by
    by_contra v
    exact k (mul_right_cancel₀ v t)
  exact Sense.vector_ne _ (Prod.ext (l _ a) (l _ b))

theorem offset_angle (k : 0 < r) (n) :
    turn n ∘ sideCurve r = offset r (fun z => n • z) := by
  rw [← shell_parallel]
  funext z
  simp [Function.comp_apply,turn_shell _ _ k.le,offset,shearAngle,parallel]

theorem linkMap_both {L M : I → Angle → X}
    (p : Continuous (Function.uncurry L)) (q : Continuous (Function.uncurry M)) :
    Continuous (Function.uncurry fun i => linkMap (L i) (M i)) := by
  let f (z : Bool × I × Angle) := linkMap (L z.2.1) (M z.2.1) (z.1,z.2.2)
  have w : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    rintro (_|_)
    · exact p
    exact q.comp (continuous_fst.prodMk continuous_snd.neg)
  exact w.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
