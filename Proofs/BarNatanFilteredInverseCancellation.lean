import Proofs.BarNatanReidemeisterTwoLift
import Proofs.BarNatanMirrorFiltration
import Proofs.BarNatanFilteredCycling

/-! Reidemeister II preserves the reduced Bar–Natan canonical filtration. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open MirrorCube (mirror mirrorWord mirror_knot canonical_mirror_filtration)
open BarNatanCycling (knot_cycle canonical_cycle)
open Reduction (canonicalClassAbove)

variable {n : Nat}

private theorem mirror_pair (i : Fin n) (sign : Sign) (w : BraidWord n) :
    mirror ⟨n,pairWord i sign w⟩ = ⟨n,pairWord i sign.flip (mirrorWord w)⟩ := by
  cases sign <;> rfl

/-- The filtration is unchanged by deleting a leading adjacent inverse pair. -/
theorem canonical_cancel (i : Fin n) (sign : Sign) (w : BraidWord n) (knot : IsKnot ⟨n,w⟩) (q : Int) :
    canonicalClassAbove ⟨n,pairWord i sign w⟩ q ↔ canonicalClassAbove ⟨n,w⟩ q := by
  have afterKnot := (knot_cancel i sign w).mpr knot
  obtain ⟨a,old,oldMirror⟩ := canonical_mirror_filtration ⟨n,w⟩ knot
  obtain ⟨b,new,newMirror⟩ := canonical_mirror_filtration ⟨n,pairWord i sign w⟩ afterKnot
  have up : a ≤ b := (new a).mp (canonical_insert i sign w knot a ((old a).mpr (Int.le_refl _)))
  have mirrorKnot : IsKnot ⟨n,mirrorWord w⟩ := (mirror_knot ⟨n,w⟩).mpr knot
  have mirrorAbove : canonicalClassAbove ⟨n,pairWord i sign.flip (mirrorWord w)⟩ (-a) :=
    canonical_insert i sign.flip (mirrorWord w) mirrorKnot (-a) ((oldMirror (-a)).mpr (Int.le_refl _))
  have down : -a ≤ -b := (newMirror (-a)).mp (by rwa [mirror_pair])
  have same : a = b := by omega
  rw [new, old, same]

/-- Deleting an adjacent inverse pair in any braid context preserves knot status. -/
theorem knot_cancel_in_context (i : Fin n) (sign : Sign) (front back : BraidWord n) :
    IsKnot ⟨n,front ++ pairWord i sign back⟩ ↔ IsKnot ⟨n,front ++ back⟩ := by
  have rotateLeft := knot_cycle front (pairWord i sign back)
  have rotateRight := knot_cycle front back
  have middle := knot_cancel i sign (back ++ front)
  exact rotateLeft.trans (middle.trans rotateRight.symm)

/-- The Artin inverse-crossing cancellation relation preserves the
canonical filtration with either sign order, any prefix and any suffix. -/
theorem canonical_cancel_in_context (i : Fin n) (sign : Sign) (front back : BraidWord n)
    (knot : IsKnot ⟨n, front ++ pairWord i sign back⟩) (q : Int) :
    canonicalClassAbove ⟨n,front ++ pairWord i sign back⟩ q ↔ canonicalClassAbove ⟨n,front ++ back⟩ q := by
  have rotateLeft := canonical_cycle front (pairWord i sign back) knot q
  have afterKnot := (knot_cancel_in_context i sign front back).mp knot
  have rotateRight := canonical_cycle front back afterKnot q
  have middle := canonical_cancel i sign (back ++ front) ((knot_cycle front back).mp afterKnot) q
  exact rotateLeft.trans (middle.trans rotateRight.symm)

end Jones.Khovanov.BarNatanReidemeisterTwo
