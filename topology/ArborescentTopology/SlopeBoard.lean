import ArborescentTopology.SlopeInterval

/-!
# An adapted open tube from a single regular curve with straight crossing visits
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

structure RegularCurve (c : Angle → Plane) (g : Angle → ℝ) (u : Visit n → ℝ)
    (t : Fin n → Bool) : Prop where
  cont : Continuous c
  height : Continuous g
  speed : Moving c
  fibers : ∀ z z', c z = c z' → z = z' ∨ Meeting u z z' ∨ Meeting u z' z
  crosses : ∀ i, CrossAt c g (u (i,false)) (u (i,true)) (t i)
  gap : ∃ w x, Run c g w x ∧ x ∈ Ioo (0:ℝ) 2 ∧ ∀ i, u i ∈ Ioo (0:ℝ) x

theorem ribbon_core (δ : ℝ) (c : Angle → Plane) (z : Angle) :
    ribbon δ c (z,0) = c z := by simp [ribbon]

theorem RegularCurve.prepare (p : RegularCurve c g u t) :
    ∃ (δ : ℝ) (w : Space) (a d : ℝ), Prepared (ribbon δ c) g u t w a d ∧
      ∀ i, u i ∈ Ioo 0 a := by
  obtain ⟨w,x,l,k,b⟩ := p.gap
  have v : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, Junction (ribbon δ c) g (u (i,false)) (u (i,true)) (t i) :=
    eventually_all.mpr fun i => (p.crosses i).chart
  obtain ⟨δ,o,h,j,a,d,q,r,m,f,z⟩ :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      (p.speed.field.and (v.and (l.after k b)))).exists
  refine ⟨δ,w,a,d,⟨Nonzero.immersed h o p.cont,p.height,?_,j,q,r,m,?_,p.speed.travel δ g⟩,f⟩
  · intro y y'
    rw [ribbon_core,ribbon_core]
    exact p.fibers y y'
  exact Eventually.of_forall fun _ s v y _ => z s v y

theorem RegularCurve.standard (p : RegularCurve c g u t) :
    ∃ (A : Frame) (w : Space) (a d : ℝ), A.knot = Brown.embedPt ∘ arc c g ∧
      Standard A u t w a d ∧ ∀ i, u i ∈ Ioo 0 a := by
  obtain ⟨δ,w,a,d,l,h⟩ := p.prepare
  obtain ⟨A,b,v⟩ := l.standard
  have e : line (ribbon δ c) g = arc c g := by funext z; simp [line,ribbon_core,arc]
  rw [e] at b
  exact ⟨A,w,a,d,b,v,h⟩

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
