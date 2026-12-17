import ArborescentTopology.TwistInterval

/-!
# Normal coordinates of the two opposite strands of the cable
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

namespace Twists

variable {x y u : ℝ} {m : ℕ} {t : Fin m → Bool}

variable {c : Fin m → ℝ} {a d : ℝ} {i j : Fin m}

def normalAt (r : ℝ) (F : Angle → Angle) (b : Bool) (z : Angle) :=
  ray (sign b*r/2) (F z+east)

theorem centered_at (r F b z) :
    centered r F (b,turnBack b z) = (z,normalAt r F b z) := by
  cases b <;> simp [centered,linkMap,offset,normalAt,shell,turnBack,sign]

def movement (r : ℝ) (c : Fin m → ℝ) (t : Fin m → Bool) (b : Bool) (x : ℝ) :=
  normalAt r (circular (schedule r c t)) b (phase x)

theorem Near.movement (p : Near r c i x) (h : 0 < r) (v : x ∈ Ico (0:ℝ) 2) (t) (b) :
    let a := sign b * sign (even (priorTurns t i))
    let l := ramp r (c i) x
    Twists.movement r c t b x = (a*(r*(1-2*l)),a*sign (!(t i))*(r*min l (1-l))) := by
  have w := ramp_mem r (c i) x
  rw [Twists.movement,normalAt,circular_at _ v,p.angle h,Winding.ray]
  simp only [vector_add,meridian_run (!(t i)) w.1 w.2]
  apply Prod.ext <;> dsimp only <;> ring

theorem fixed (k : ℤ) :
    vector (phase k+east) = (sign (even k)*2,0) := by
  have t := vector_add k 0
  simpa [phase,east_vector] using t

theorem Spaced.outside (p : Spaced r c) (t) (v : x ∈ Ico (0:ℝ) 2)
    (l : ∀ i, x ∉ Icc (c i-r) (c i+r)) :
    ∃ k : ℤ, ∀ b, movement r c t b x = (sign b*sign (even k)*r,0) := by
  obtain ⟨k,e⟩ := p.flat t l
  refine ⟨k,fun b => ?_⟩
  rw [movement,normalAt,circular_at _ v,e,Winding.ray,fixed]
  simp
  ring

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
