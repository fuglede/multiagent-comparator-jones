import ArborescentTopology.CableAffine

/-!
# Ambient knot isotopy matches all framed parallels up to translation and a common sign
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

def Related (A B : Frame) (a b : ℤ) :=
  ∀ r > (0:ℝ), ∀ s > (0:ℝ),
    ∃ c, Deforms ((A.twist a).twin r) ((B.twist b).twin s ∘ direction c)

/-- Absolute framing indices depend on the tubular charts. The same
affine isometry matches all choices, regardless of the two radii. -/
theorem affine (h : Ambient (range A.knot) (range B.knot)) :
    ∃ j k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ a, A.Related B a (j + k*a) := by
  obtain ⟨H,e,i,p⟩ := align h
  obtain ⟨r,m,n,d,g⟩ := p.measure
  refine ⟨m*d,n*d,?_,fun a _ t _ u => p.integral i g ?_ u t⟩
  · rcases g.meridian with h|h <;> rcases g.longitude with l|l <;> simp [h,l]
  rcases g.longitude with l|l <;> rw [l] <;> ring

theorem adjacent (h : Ambient (range A.knot) (range B.knot)) (a : ℤ) :
    ∃ b : ℤ, (A.Related B a b ∧ A.Related B (a+1) (b+1)) ∨
      (A.Related B a (b+1) ∧ A.Related B (a+1) b) := by
  obtain ⟨j,k,t,l⟩ := affine h
  rcases t with rfl|rfl
  · refine ⟨j+a,.inl ⟨by simpa using l a,?_⟩⟩
    simpa [add_assoc] using l (a+1)
  refine ⟨j+ -1*(a+1),.inr ⟨?_,l _⟩⟩
  rw [show j + -1*(a+1)+1 = j + -1*a by ring]
  exact l _

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
