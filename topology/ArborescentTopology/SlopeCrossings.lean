import ArborescentTopology.SlopeExact

/-!
# Straight horizontal and vertical visits give the prescribed local cable charts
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

open scoped NNReal

variable {f L : Angle → ℝ} {z : Angle} {δ : ℝ} {K : ℝ≥0} {c : Angle → Plane}

def arc (c : Angle → Plane) (g : Angle → ℝ) (z : Angle) : Space := (c z,g z)

def CrossAt (c : Angle → Plane) (g : Angle → ℝ) (x y : ℝ) (b : Bool) :=
  ∃ (P : Plane) (h l : ℝ),
    (∀ᶠ s in 𝓝 x, arc c g (phase s) = ((P.1+(s-x),P.2),h)) ∧
    (∀ᶠ s in 𝓝 y, arc c g (phase s) = ((P.1,P.2+(s-y)),l)) ∧ h ≠ l ∧ b = decide (l < h)

theorem horizontal {P : Plane} {h : ℝ}
    (p : ∀ᶠ s in 𝓝 x, arc c g (phase s) = ((P.1+(s-x),P.2),h)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Branch (ribbon δ c) g x (horizontalAt P x h) := by
  have a : ∀ᶠ s in 𝓝 x, (Prod.fst ∘ c) (phase s) = (P.1-x)+s := by
    filter_upwards [p] with s i
    rw [Function.comp_apply,(Prod.mk.inj i).1]
    dsimp; ring
  have b : ∀ᶠ s in 𝓝 x, (Prod.snd ∘ c) (phase s) = P.2 :=
    p.mono fun _ i => congrArg (Prod.snd ∘ Prod.fst) i
  filter_upwards [affine_weight a,constant_weight b] with δ k j
  filter_upwards [(continuous_fst.tendsto (x,(0:Plane))).eventually (p.and (k.and j))]
    with v q
  obtain ⟨i,o,r⟩ := q
  obtain ⟨m,n⟩ := Prod.mk.inj i
  simp [stack,ribbon,heading,m,n,o,r,horizontalAt]

theorem vertical {P : Plane} {l : ℝ}
    (p : ∀ᶠ s in 𝓝 y, arc c g (phase s) = ((P.1,P.2+(s-y)),l)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Branch (ribbon δ c) g y (verticalAt P y l) := by
  have a : ∀ᶠ s in 𝓝 y, (Prod.snd ∘ c) (phase s) = (P.2-y)+s := by
    filter_upwards [p] with s i
    rw [Function.comp_apply,(Prod.mk.inj i).1]
    dsimp; ring
  have b : ∀ᶠ s in 𝓝 y, (Prod.fst ∘ c) (phase s) = P.1 :=
    p.mono fun _ i => congrArg (Prod.fst ∘ Prod.fst) i
  filter_upwards [affine_weight a,constant_weight b] with δ k j
  filter_upwards [(continuous_fst.tendsto (y,(0:Plane))).eventually (p.and (k.and j))]
    with v q
  obtain ⟨i,o,r⟩ := q
  obtain ⟨m,n⟩ := Prod.mk.inj i
  simp [stack,ribbon,heading,m,n,o,r,verticalAt,sub_eq_add_neg]

theorem CrossAt.chart {b : Bool} (k : CrossAt c g x y b) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Junction (ribbon δ c) g x y b := by
  obtain ⟨P,h,l,u,v,m,n⟩ := k
  filter_upwards [horizontal u,vertical v] with δ i j
  exact ⟨P,h,l,i,j,m,n⟩

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
