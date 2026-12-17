import ArborescentTopology.BoardFibers

/-!
# Actual drawings of all integer cables in one adapted tubular chart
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

structure Standard (A : Frame) (u : Visit n → ℝ) (s : Fin n → Bool)
    (w : Space) (a d : ℝ) : Prop extends Board A u s where
  start : 0 ≤ a
  interval : a < d
  finish : d ≤ 2
  strip : ∀ᶠ r in 𝓝[>] (0:ℝ), DiagonalOn A w r a d
  travel : ∀ᶠ r in 𝓝[>] (0:ℝ), LocalOrder (rail A r 0)

variable {j' : ℤ}

theorem Standard.drawn (g : Standard A u s w a d) (k : Clock R u a)
    (l : StrictMono c) (y : ∀ i, c i ∈ Ioo a d) (v : Twists.sum t = 2*j') :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Timing R u r c a d,
      Drawn (Twists.drawing A r c t) (p.plan s t) := by
  filter_upwards [k.timing g.start g.interval g.finish l y,g.strip,g.travel,
    g.toBoard.uniform.filter_mono nhdsWithin_le_nhds,
    g.toBoard.extend.filter_mono nhdsWithin_le_nhds] with r p q e f j
  exact ⟨p,Drawn.of_linear (rail_cont A r (p.fits.cont v))
    (p.fits.regular v q e) (p.charts s t j q) (p.fibers s t f)⟩

theorem Standard.clasp (g : Standard A u s w a d) (k : Clock R u a)
    (t : Fin m → Bool) (b : Bool) (v : Twists.sum (m:=m+1) (Fin.snoc t b) = 2*j') :
    WithClasp R s t b A j' := by
  obtain ⟨c,l,y⟩ := choose_centers g.interval m
  obtain ⟨r,p,q⟩ := (g.drawn k l y v).exists
  exact ⟨p.plan s (Fin.snoc t b),_,_,_,r,p.places _ _,p.order,p.signs _ _,q,p.fits.pos,
    centered_degree (schedule_cont ..) (p.fits.ends v) _ p.fits.pos⟩

theorem Standard.tube (g : Standard A u s w a d) (k : Clock R u a) :
    TubeDrawings R s A := by
  intro i
  obtain ⟨m,t,v,p⟩ := Twists.adjacent i
  exact ⟨m,t,true,g.clasp k _ _ v,g.clasp k _ _ p⟩

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
