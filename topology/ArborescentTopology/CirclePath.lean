import ArborescentTopology.CircleLift

/-!
# Straightening a parametrization without folding a circle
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

open Periods

variable {f g : ℝ → ℝ} {e : Angle ≃ₜ Angle}

def CirclePath (u v : Angle → Angle) :=
  ∃ F : I → Angle → Angle, Continuous (Function.uncurry F) ∧
    (∀ i, Function.Injective (F i)) ∧ F 0 = u ∧ F 1 = v

def interpolateLift (f : ℝ → ℝ) (i : I) (x : ℝ) := x + (1-i.val)*(f x - x)

theorem interpolate_strict (p : StrictMono f) (i : I) : StrictMono (interpolateLift f i) := by
  intro x y g
  unfold interpolateLift
  rcases i.prop.2.eq_or_lt with h|h
  · simpa [h]
  linarith [mul_lt_mul_of_pos_left (p g) (sub_pos.mpr h),mul_le_mul_of_nonneg_left g.le i.prop.1]

theorem interpolate_turn (h : ∀ t, f (t+2) = f t + 2) (i : I) (x) :
    interpolateLift f i (x+2) = interpolateLift f i x + 2 := by
  unfold interpolateLift
  rw [h]
  ring

theorem circle_path_of_lift {u : Angle → Angle} (c : Continuous f) (p : StrictMono f)
    (w : ∀ t, phase (f t) = u (phase t)) (h : ∀ t, f (t+2) = f t + 2) :
    CirclePath u id := by
  have a (x y) (e : phase x = phase y) : f x - x = f y - y := by
    obtain ⟨m,rfl⟩ := phase_iff.mp e
    rw [full_turns h]
    ring
  obtain ⟨v,j,d⟩ := Graph.factor phase_quotient.isQuotientMap (c.sub continuous_id) a
  let F (i : I) (z : Angle) := z + phase ((1-i.val)*v z)
  have l (i x) : F i (phase x) = phase (interpolateLift f i x) := by
    unfold F
    rw [d]
    rfl
  refine ⟨F,continuous_snd.add (phase_quotient.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (j.comp continuous_snd))),?_,?_,?_⟩
  · intro i x y r
    obtain ⟨x,rfl⟩ := phase_quotient.surjective x
    obtain ⟨y,rfl⟩ := phase_quotient.surjective y
    rw [l,l] at r
    obtain ⟨m,k⟩ := phase_iff.mp r
    refine phase_iff.mpr ⟨m,(interpolate_strict p i).injective ?_⟩
    rw [full_turns (interpolate_turn h i),k,mul_comm (m:ℝ)]
  · funext z
    obtain ⟨x,rfl⟩ := phase_quotient.surjective z
    rw [l,← w]
    congr 1
    simp [interpolateLift]
  funext z
  simp [F,phase]

theorem circle_path (e : Angle ≃ₜ Angle) : ∃ b, CirclePath e (turnBack b) := by
  obtain ⟨b,f,c,p,w,h⟩ := lifted_forward e
  obtain ⟨F,k,j,u,v⟩ := circle_path_of_lift (u:=turnBack b ∘ e) c p w h
  refine ⟨b,fun i => turnBack b ∘ F i,(turnBack b).continuous.comp k,
    fun i => (turnBack b).injective.comp (j i),?_,?_⟩
  · change turnBack b ∘ F 0 = _
    rw [u]
    exact funext fun _ => turnBack_twice _ _
  change turnBack b ∘ F 1 = _
  rw [v]
  rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
