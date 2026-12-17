import ArborescentTopology.CableTwist

/-!
# The affine integer map on normal framings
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

structure Degrees (A B : Frame) (H : Isotopy RoundThree) (r : ℝ) (m n d : ℤ) : Prop where
  room : Contains (A.overlap B H) r
  pos : 0 < r
  meridian : n = 1 ∨ n = -1
  longitude : d = 1 ∨ d = -1
  angle : SameClass (readAngle (A.coordinates B H) r) (Graph.form m n)
  core : SameClass (readCore (A.coordinates B H) r) (Graph.form d 0)

theorem Matches.measure (p : Matches A B H e) : ∃ r m n d, Degrees A B H r m n d := by
  obtain ⟨r,k,g⟩ := small_torus (A.overlap_open B H) p.transition.contains
  obtain ⟨m,n,t,u⟩ := p.degrees g k
  obtain ⟨d,w,j⟩ := class_homeo e
  have l := (p.transition.core_class g k).trans (j.pre continuous_fst)
  rw [show timesAngle d ∘ (Prod.fst : Torus → Angle) = Graph.form d 0 by
    funext z;simp [Graph.form,timesAngle]] at l
  exact ⟨r,m,n,d,g,k,t,w,u,l⟩

theorem affine_form (a b m n d : ℤ) :
    (Graph.form m n ∘ shearAngle a) + (-b) • (Graph.form d 0 ∘ shearAngle a) =
      Graph.form (m + n*a - b*d) n := by
  funext z
  change Graph.form m n (shearAngle a z) + (-b) • Graph.form d 0 (shearAngle a z) = _
  simp only [Graph.form,shearAngle,zero_smul,
    add_zero,smul_add,add_smul,sub_smul,mul_smul,neg_smul]
  abel

theorem Matches.framed (p : Matches A B H e) (j : Degrees A B H r m n d) (a b : ℤ) :
    SameClass (readAngle ((A.twist a).coordinates (B.twist b) H) r)
      (Graph.form (m + n*a - b*d) n) := by
  rw [p.twisted_bearing j.room j.pos,← affine_form]
  exact (j.angle.pre (shearAngle_cont _)).add ((j.core.pre (shearAngle_cont _)).smul _)

theorem Matches.integral (p : Matches A B H e) (i : ∀ x, H.atTime 0 x = x)
    (j : Degrees A B H r m n d) (h : m + n*a - b*d = 0) {t : ℝ} (u : 0 < s) (v : 0 < t) :
    ∃ c, Deforms ((A.twist a).twin t) ((B.twist b).twin s ∘ direction c) := by
  have l := p.framed j a b
  rw [h] at l
  exact (p.twist a b).unit i (twisted_torus j.room _ _) j.pos
    (class_meridian l j.meridian) u v

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
