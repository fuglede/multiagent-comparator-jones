import ArborescentTopology.CablePoints

/-!
# A local model for a planar crossing inside a tubular chart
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

def horizontalAt (P : Plane) (x h : ℝ) (v : ℝ × Plane) : Space :=
  ((P.1+(v.1-x),P.2+v.2.1),h+v.2.2)

def verticalAt (P : Plane) (y l : ℝ) (v : ℝ × Plane) : Space :=
  ((P.1-v.2.1,P.2+(v.1-y)),l+v.2.2)

def AgreesAt (A : Frame) (x : ℝ) (f : ℝ × Plane → Space) :=
  ∀ᶠ v : ℝ × Plane in 𝓝 (x,0), A.place (phase v.1,v.2) = f v

def PatchAt (A : Frame) (x y : ℝ) (s : Bool) :=
  ∃ (P : Plane) (h l : ℝ), AgreesAt A x (horizontalAt P x h) ∧
    AgreesAt A y (verticalAt P y l) ∧ h ≠ l ∧ s = decide (l < h)

def SquareAt (x y : ℝ) (p q : Normal) :=
  p.1 = phase (x-q.2.1) ∧ q.1 = phase (y+p.2.1)

theorem AgreesAt.lift {f : ℝ × Plane → Space} (g : AgreesAt A x f) :
    ∀ᶠ p : Normal in 𝓝 (phase x,0), ∃ k : ℝ, p.1 = phase k ∧ A.place p = f (k,p.2) := by
  have t := (phase_quotient.isOpenMap.prodMap (IsOpenMap.id (X:=Plane))).image_mem_nhds g
  filter_upwards [t] with p e
  obtain ⟨v,j,rfl⟩ := e
  exact ⟨v.1,rfl,j⟩

theorem PatchAt.square {b : Bool} (k : PatchAt A x y b) :
    ∀ᶠ v : Normal × Normal in 𝓝 ((phase x,0),(phase y,0)),
      (A.place v.1).1 = (A.place v.2).1 → SquareAt x y v.1 v.2 := by
  obtain ⟨P,h,l,g,j,_⟩ := k
  filter_upwards [(continuous_fst.tendsto ((phase x,(0:Plane)),(phase y,(0:Plane)))).eventually g.lift,
    (continuous_snd.tendsto ((phase x,(0:Plane)),(phase y,(0:Plane)))).eventually j.lift] with z u v e
  obtain ⟨a,t,m⟩ := u
  obtain ⟨d,r,w⟩ := v
  rw [m,w,horizontalAt,verticalAt,Prod.mk.injEq] at e
  constructor
  · exact t.trans (congrArg phase (by linarith [e.1]))
  exact r.trans (congrArg phase (by linarith [e.2]))

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
