import ArborescentTopology.CableShell

/-!
# Sufficiency of a longitude in an angular neighborhood on a single torus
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

def bearing (z : Normal) := arg z.2 - east

def readAngle (f : Normal → Normal) (r : ℝ) := bearing ∘ f ∘ shell r

def positiveSide : Set Angle := {u | 0 < (vector (u + east)).1}

theorem bearing_shell (k : 0 < r) (z) : bearing (shell r z) = z.2 := by
  simp [bearing,shell,arg_ray (half_pos k)]

theorem bearing_cont : ContinuousOn bearing punctured := by
  intro z h
  have t := arg_cont ((punctured_iff _).mp h)
  exact ((t.comp continuous_snd.continuousAt).sub continuousAt_const).continuousWithinAt

theorem bearing_positive {z} (p : z ∈ punctured) :
    bearing z ∈ positiveSide ↔ 0 < z.2.1 := by
  have g := (punctured_iff z).mp p
  change 0 < (vector (arg z.2 - east + east)).1 ↔ _
  rw [sub_add_cancel,arg_eq g]
  exact div_pos_iff_of_pos_right (Winding.norm_pos g)

theorem positive_near : positiveSide ∈ 𝓝 (0 : Angle) := by
  have h : IsOpen positiveSide :=
    isOpen_lt continuous_const (vector_cont.comp (continuous_id.add continuous_const)).fst
  exact h.mem_nhds (by simp [positiveSide,east_vector])

theorem Transition.continuous_angle (p : Transition U e f) (g : Contains U r)
    (k : 0 < r) : Continuous (readAngle f r) :=
  continuousOn_univ.mp (bearing_cont.comp (p.cont.comp (shell_at r).continuousOn
    (fun _ h => (g.maps k h).1)) (p.off.comp (g.maps k)))

def Longitude (w : Torus → Angle) :=
  ∃ q, Curves univ parallel q ∧ ∀ z, w (q z) ∈ positiveSide

theorem Transition.reaches (p : Transition U e f) (g : Contains U r)
    (k : 0 < r) (h : Longitude (readAngle f r)) : Reaches U r f := by
  obtain ⟨q,m,w⟩ := h
  have j := m.map (shell_at r).continuousOn (shell_inj k).injOn (g.maps k)
  rw [shell_parallel] at j
  exact ⟨_,j,fun z => (bearing_positive (p.off (g.maps k (mem_univ (q z))))).mp (w z)⟩

theorem Frame.Matches.longitude {A B : Frame} {H} (p : A.Matches B H e)
    (i : ∀ x, H.atTime 0 x = x) (g : Contains (A.overlap B H) r) (k : 0 < r)
    (h : Longitude (readAngle (A.coordinates B H) r)) {d : ℝ} (u : 0 < s) (v : 0 < d) :
    ∃ b, Deforms (A.twin d) (B.twin s ∘ direction b) :=
  p.transfer i k g.room (p.transition.reaches g k h) u v

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
