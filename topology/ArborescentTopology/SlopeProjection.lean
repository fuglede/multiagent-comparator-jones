import ArborescentTopology.SlopeBoard

/-!
# Comparing projections using only a single regular parametrization for each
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

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

open Twists Screen.Bracket

variable {A : Frame} {n : ℕ} {u : Visit n → ℝ} {t : Fin n → Bool}
    {w : Space} {a d : ℝ}

open Diagram CircuitOrder

variable {K L : Set RoundThree} {m : ℕ} {P : Projection K n} {Q : Projection L m}
    {a₀ : IsCircle K} {b₀ : IsCircle L}

/-- A parametrization of the projection, allowing a preliminary isotopy
that preserves the recorded signed cyclic list of crossings. -/
def RegularForm (_ : Projection K n) (_ : IsCircle K) :=
  ∃ (D : Crossings K n) (e : Angle ≃ₜ K) (c : Angle → Plane) (g : Angle → ℝ)
    (u : Visit n → ℝ), Ambient K (range (Brown.embedPt ∘ arc c g)) ∧
    RegularCurve c g u (Sense.signAt e D) ∧ Function.Injective u ∧
    ∀ π : Equiv.Perm (Visit n), Spells (D.index e) π (Sense.signAt e D) →
      Next (phase ∘ u) π

theorem RegularForm.standard (p : RegularForm P a₀) : StandardForm P a₀ := by
  obtain ⟨D,e,c,g,u,k,f,i,v⟩ := p
  obtain ⟨A,w,a,d,l,h,j⟩ := f.standard
  exact ⟨D,e,A,u,w,a,d,by rwa [l],h,j,i,v⟩

theorem RegularForm.polynomial (p : RegularForm P a₀) (q : RegularForm Q b₀)
    (t : Ambient K L) : P.polynomial a₀ = Q.polynomial b₀ :=
  p.standard.polynomial q.standard t

theorem bands_of_regular (p : ∀ {K : Set RoundThree} {n : ℕ} (P : Projection K n)
    (c : IsCircle K), RegularForm P c) : BandProperty :=
  bands_of_standard fun P c => (p P c).standard

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
