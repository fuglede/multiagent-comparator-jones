import ArborescentTopology.NormalInverse

/-!
# The meridian of an ambiently transported tube has degree one up to sign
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

theorem form_pull {l : Angle → Torus} (k : SameClass (Prod.fst ∘ l) (timesAngle 0))
    (p : SameClass (Prod.snd ∘ l) (timesAngle d)) (m n) :
    SameClass (Graph.form m n ∘ l) (timesAngle (n*d)) := by
  have t := (k.smul m).add (p.smul n)
  rw [show (m • timesAngle 0 + n • timesAngle d) = timesAngle (n*d) by
    funext z;simp [timesAngle,mul_smul]] at t
  exact t

theorem Transition.unit (p : Transition U e f) (g : Contains U r)
    (t : SameClass (readAngle f r) (Graph.form m n))
    {l : Angle → Normal} (h : TestCircle f r l) : n = 1 ∨ n = -1 := by
  have c := onto_cont.comp_continuous h.cont (fun z => inside_off (h.small z))
  obtain ⟨d,k⟩ := circle_class c.snd
  have v := ((p.angular g h.cont h.small).trans (t.pre c)).trans
    (form_pull (l:=ontoTorus ∘ l) h.zero k m n)
  rw [h.reads] at v
  have y := unique_degree (class_id.symm.trans v)
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨d,y⟩)

namespace Frame

variable {A B : Frame} {H : Isotopy RoundThree}

theorem Matches.inverse (p : Matches A B H e) : Matches B A H.inverse e.symm := by
  intro z
  exact (H.atTime 1).symm_apply_eq.mpr (by rw [p,e.apply_symm_apply])

theorem invert {z} (h : z ∈ B.overlap A H.inverse) :
    A.coordinates B H (B.coordinates A H.inverse z) = z := by
  have u : A.spatial (B.coordinates A H.inverse z) = (H.atTime 1).symm (B.spatial z) :=
    read_back h
  have v : B.coordinates A H.inverse z ∈ A.overlap B H :=
    ⟨z,by rw [Function.comp_apply,u,Homeomorph.apply_symm_apply]⟩
  apply B.spatial_open.injective
  rw [read_back v,u,Homeomorph.apply_symm_apply]

theorem Matches.degrees (p : Matches A B H e)
    (g : Contains (A.overlap B H) r) (k : 0 < r) :
    ∃ m n, (n = 1 ∨ n = -1) ∧ SameClass (readAngle (A.coordinates B H) r) (Graph.form m n) := by
  obtain ⟨m,n,t⟩ := angle_class (p.transition.continuous_angle g k)
  obtain ⟨_,v⟩ := inverse_circle p.inverse.transition (B.overlap_open A H.inverse)
    (fun _ h => invert h) k
  exact ⟨m,n,p.transition.unit g t v,t⟩

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
