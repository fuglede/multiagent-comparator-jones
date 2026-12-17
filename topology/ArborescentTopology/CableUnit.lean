import ArborescentTopology.CableNear

/-!
# Transport for an angular map with zero longitude and unit meridian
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

variable {F G : Angle → ℝ} {a : ℝ}

def UnitMeridian (w : Torus → Angle) := DegreeOne w ∨ DegreeOne (-w)

theorem UnitMeridian.loop {w} (t : UnitMeridian w) :
    ∃ F G, Continuous F ∧ Continuous G ∧ ∀ z, w (traceLoop F G z) ∈ positiveSide := by
  rcases t with p|p
  · exact p.near positive_near
  obtain ⟨F,G,c,d,h⟩ := p.near (neg_mem_nhds_zero Angle positive_near)
  exact ⟨F,G,c,d,fun z => by simpa using h z⟩

theorem Transition.realize (p : Transition U e f) (h : IsOpen U) (g : Contains U r)
    (k : 0 < r) (t : UnitMeridian (readAngle f r)) :
    Reaches U r f := by
  obtain ⟨F,G,c,d,w⟩ := t.loop
  exact thread_small h g k p.cont c d fun z =>
    (bearing_positive (p.off (g.maps k (mem_univ (traceLoop F G z))))).mp (w z)

theorem Frame.Matches.unit {A B : Frame} {H} (p : A.Matches B H e)
    (i : ∀ x, H.atTime 0 x = x) (g : Contains (A.overlap B H) r) (k : 0 < r)
    (h : UnitMeridian (readAngle (A.coordinates B H) r)) {d : ℝ} (u : 0 < s) (v : 0 < d) :
    ∃ b, Deforms (A.twin d) (B.twin s ∘ direction b) :=
  p.transfer i k g.room (p.transition.realize (A.overlap_open B H) g k h) u v

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
