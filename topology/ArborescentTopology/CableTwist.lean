import ArborescentTopology.NormalTwist

/-!
# How a change of framing acts on the coordinate transition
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

open Winding

variable {a b d m n : ℤ} {w : Torus → Angle} {v : Normal}

namespace Frame

variable {A B : Frame} {H : Isotopy RoundThree}

def twist (A : Frame) (n : ℤ) : Frame :=
  ⟨A.place ∘ turn n,A.embedding.comp (twistHomeo n).isOpenEmbedding⟩

theorem twist_spatial (A : Frame) (n v) : (A.twist n).spatial v = A.spatial (turn n v) := rfl

theorem twist_knot (A : Frame) (n) : (A.twist n).knot = A.knot := by
  funext z
  rw [knot,Function.comp_apply,twist_spatial,turn_core]
  rfl

theorem Matches.twist (p : Matches A B H e) (a b) :
    Matches (A.twist a) (B.twist b) H e := by
  intro z
  rw [twist_knot,twist_knot,p]

theorem turn_back (n v) : turn n (turn (-n) v) = v := (twistHomeo n).apply_symm_apply _

theorem twisted_overlap (h : turn a v ∈ A.overlap B H) (b : ℤ) :
    v ∈ (A.twist a).overlap (B.twist b) H :=
  ⟨turn (-b) (A.coordinates B H (turn a v)),by
    rw [twist_spatial,turn_back,read_back h]
    rfl⟩

theorem twisted_coords (h : turn a v ∈ A.overlap B H) (b : ℤ) :
    (A.twist a).coordinates (B.twist b) H v =
      turn (-b) (A.coordinates B H (turn a v)) := by
  apply (B.twist b).spatial_open.injective
  rw [read_back (twisted_overlap h b),twist_spatial,twist_spatial,turn_back,read_back h]

theorem twisted_torus (g : Contains (A.overlap B H) r) (a b : ℤ) :
    Contains ((A.twist a).overlap (B.twist b) H) r := by
  intro t h z
  apply twisted_overlap
  rw [turn_shell _ _ h.1]
  exact g t h _

theorem Matches.twisted_bearing (p : Matches A B H e) (g : Contains (A.overlap B H) r)
    (k : 0 < r) (a b : ℤ) :
    readAngle ((A.twist a).coordinates (B.twist b) H) r =
      (readAngle (A.coordinates B H) r ∘ shearAngle a) +
        (-b) • (readCore (A.coordinates B H) r ∘ shearAngle a) := by
  funext z
  have t := p.transition.off (g.maps k (mem_univ (shearAngle a z)))
  have l : turn a (shell r z) ∈ A.overlap B H := by
    rw [turn_shell _ _ k.le]
    exact g _ ⟨k.le,le_rfl⟩ _
  rw [readAngle,Function.comp_apply,Function.comp_apply,twisted_coords l,turn_shell _ _ k.le,
    turn_bearing _ t]
  rfl

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
