import ArborescentTopology.BoardDrawn

/-!
# Comparing two projections admitting standard tubular coordinates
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

variable {j₀ : Fin n} {o : Bool}

open Diagram

variable {K L : Set RoundThree} {P₀ : Projection K n} {Q₀ : Projection L m}
    {a₀ : IsCircle K} {b₀ : IsCircle L}

/-- A geometric normal form of one projection. The same unsigned
cyclic visits and signs occur on a core ambiently isotopic to K. -/
def StandardForm (_ : Projection K n) (_ : IsCircle K) :=
  ∃ (D : Crossings K n) (e : Angle ≃ₜ K) (A : Frame) (u : Visit n → ℝ)
    (w : Space) (a d : ℝ), Ambient K (range A.knot) ∧
    Standard A u (Sense.signAt e D) w a d ∧
    (∀ i, u i ∈ Ioo (0:ℝ) a) ∧ Function.Injective u ∧
    ∀ π : Equiv.Perm (Visit n), Spells (D.index e) π (Sense.signAt e D) →
      Next (phase ∘ u) π

theorem StandardForm.bands (p : StandardForm P₀ a₀) : HasBands P₀ a₀ := by
  obtain ⟨D,e,A,u,w,a,d,l,h,k,y,z⟩ := p
  obtain ⟨π,_,v,b⟩ := projection_core P₀ a₀ D e
  obtain ⟨R,j,f⟩ := route_for k (h.interval.le.trans h.finish) y (z π v)
  apply (h.tube f).bands _ l
  rwa [j]

theorem StandardForm.polynomial (p : StandardForm P₀ a₀) (q : StandardForm Q₀ b₀)
    (t : Ambient K L) : P₀.polynomial a₀ = Q₀.polynomial b₀ :=
  p.bands.polynomial q.bands t

theorem bands_of_standard (p : ∀ {K : Set RoundThree} {n : ℕ} (P : Projection K n)
    (c : IsCircle K), StandardForm P c) : BandProperty :=
  fun P c => (p P c).bands

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
