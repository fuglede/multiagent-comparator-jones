import ArborescentTopology.TwistFibers

/-!
# Certifying a local crossing by its linear branches and the two central heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {D : Plan ι} {i : ι} {e n o : Bool}

def LinearCross (G : Source → Space) (a d : Source) (e n o : Bool) :=
  ∃ x y u v : ℝ, 0 < u ∧ 0 < v ∧
    (∀ᶠ l in 𝓝 (0:ℝ), (G (shift a l)).1 = (x+sign e*u*l,y)) ∧
    (∀ᶠ l in 𝓝 (0:ℝ), (G (shift d l)).1 = (x,y+sign n*v*l)) ∧
    (G a).2 ≠ (G d).2 ∧ o = decide ((G d).2 < (G a).2)

theorem travel_linear {f : ℝ → ℝ} {x u : ℝ} (p : 0 < u)
    (q : ∀ l ∈ Ioo (-r) r, f l = x+sign e*u*l) : Travels f r e := by
  cases e
  · intro l a k b h
    rw [q l a,q k b]
    simp only [sign,Bool.false_eq_true,ite_false]
    linarith [mul_lt_mul_of_pos_left h p]
  intro l a k b h
  rw [q l a,q k b]
  simp only [sign,ite_true]
  linarith [mul_lt_mul_of_pos_left h p]

theorem local_levels (p : Continuous G) (v : (G a).2 ≠ (G d).2)
    (t : o = decide ((G d).2 < (G a).2)) :
    ∀ᶠ l : ℝ × ℝ in 𝓝 (0,0),
      let g := (G (shift a l.1)).2
      let h := (G (shift d l.2)).2
      g ≠ h ∧ o = decide (h < g) := by
  have u : Tendsto (fun z : ℝ × ℝ => (G (shift a z.1)).2) (𝓝 (0,0)) (𝓝 (G a).2) := by
    simpa [shift_zero,Function.comp_def,Function.uncurry] using
      (p.snd.comp (shift_continuous.comp (continuous_const (y:=a) |>.prodMk continuous_fst))).tendsto
        ((0,0) : ℝ × ℝ)
  have w : Tendsto (fun z : ℝ × ℝ => (G (shift d z.2)).2) (𝓝 (0,0)) (𝓝 (G d).2) := by
    simpa [shift_zero,Function.comp_def,Function.uncurry] using
      (p.snd.comp (shift_continuous.comp (continuous_const (y:=d) |>.prodMk continuous_snd))).tendsto
        ((0,0) : ℝ × ℝ)
  rcases v.lt_or_gt with h|h
  · filter_upwards [u.eventually_lt w h] with z g
    exact ⟨g.ne,by simp [t,h.not_gt,g.not_gt]⟩
  filter_upwards [w.eventually_lt u h] with z g
  exact ⟨g.ne',by simp [t,h,g]⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
