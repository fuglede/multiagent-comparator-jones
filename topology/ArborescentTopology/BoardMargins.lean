import ArborescentTopology.BoardUniform

/-!
# A common margin for the crossing charts and the rotated parallel
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

variable {i j : Visit n} {b e : Bool}

variable {s : Fin n → Bool} {t : Fin (m+1) → Bool} {A : Frame} {w : Space}

variable {x y : ℝ} {z z' : Angle} {p q : Normal} {P : Plane} {h l : ℝ}

def OnBranch (A : Frame) (x r : ℝ) (f : ℝ × Plane → Space) :=
  ∀ y ∈ Ioo (x-2*r) (x+2*r), ∀ v : Plane, Dist.dist v 0 ≤ r → A.place (phase y,v) = f (y,v)

def Square (A : Frame) (x y r : ℝ) (b : Bool) :=
  ∃ (P : Plane) (h l : ℝ), OnBranch A x r (horizontalAt P x h) ∧
    OnBranch A y r (verticalAt P y l) ∧ h ≠ l ∧ b = decide (l < h)

theorem AgreesAt.extend {f : ℝ × Plane → Space} (k : AgreesAt A x f) :
    ∀ᶠ r in 𝓝 (0:ℝ), OnBranch A x r f := by
  obtain ⟨ε,l,q⟩ := Metric.eventually_nhds_iff.mp k
  filter_upwards [gt_mem_nhds (half_pos l)] with r p y j v g
  apply q (y:=(y,v))
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,g.trans_lt (by linarith)⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [j.1,j.2]

theorem Board.extend (v : Board A u s) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, Square A (u (i,false)) (u (i,true)) r (s i) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨P,h,l,f,g,k,j⟩ := v.patch i
  exact (f.extend.and g.extend).mono fun _ e => ⟨P,h,l,e.1,e.2,k,j⟩

theorem meets (k : 0 < r) (u : Visit n → ℝ) (i : Visit n) (b : Bool) :
    meetAt u r i b ∈ Ioo (u i-2*r) (u i+2*r) := by
  cases b <;> simp only [meetAt,sign,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> linarith

theorem flat_normal (r : ℝ) (F : Angle → Angle) (z : Angle) (b : Bool)
    (k : F z = 0) : normalAt r F b z = (sign b*r,0) := by
  rw [normalAt,k,zero_add,Winding.ray,east_vector]
  apply Prod.ext <;> dsimp only <;> ring

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
