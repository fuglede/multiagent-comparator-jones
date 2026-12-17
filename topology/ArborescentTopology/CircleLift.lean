import ArborescentTopology.EmbeddingPath

/-!
# The two possible directions of a circle parametrization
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

theorem full_turns {c : ℝ} (p : ∀ t, f (t+2) = f t + c) (x : ℝ) (i : ℤ) :
    f (x+2*i) = f x + i*c := by
  have t := integer_period (fun n => f (x+2*n)) c (fun n => by
    rw [show x+2*((n+1:ℤ):ℝ) = x+2*n+2 by push_cast;ring,p]) i
  simpa only [Int.cast_zero,mul_zero,add_zero,zsmul_eq_mul] using t

theorem unit_turn (e : Angle ≃ₜ Angle) :
    ∃ (f : ℝ → ℝ) (n : ℤ), Continuous f ∧ (∀ t, phase (f t) = e (phase t)) ∧
      (∀ t, f (t+2) = f t + 2*n) ∧ (n = 1 ∨ n = -1) ∧ (StrictMono f ∨ StrictAnti f) := by
  obtain ⟨f,n,c,p,h⟩ := Graph.unroll_map e.continuous
  obtain ⟨g,m,b,r,k⟩ := Graph.unroll_map e.symm.continuous
  have t (x) : phase (g (f x)) = phase x := by rw [r,p,e.symm_apply_apply]
  obtain ⟨l,d⟩ := phase_iff.mp (t 0)
  have w : g ∘ f = fun x : ℝ => x+2*l := by
    refine circle_cover.eq_of_comp_eq (b.comp c) (continuous_id.add continuous_const)
      (funext fun x => ?_) 0 d
    exact (t x).trans (phase_iff.mpr ⟨l,rfl⟩).symm
  have j : Function.Injective f := by
    intro x y a
    have q := congrArg g a
    change (g ∘ f) x = (g ∘ f) y at q
    rw [w] at q
    exact add_right_cancel q
  have a : g (f (0+2)) = (0+2)+2*l := congrFun w _
  rw [h,full_turns k,d] at a
  have u : 1 = n*m := by
    have z : (1:ℝ) = n*(m:ℝ) := by linarith
    exact_mod_cast z
  exact ⟨f,n,c,p,h,Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨m,u⟩),c.strictMono_of_inj j⟩

def turnBack (b : Bool) : Angle ≃ₜ Angle := if b then Homeomorph.neg _ else Homeomorph.refl _

theorem turnBack_twice (b z) : turnBack b (turnBack b z) = z := by
  cases b
  · rfl
  exact neg_neg _

theorem lifted_forward (e : Angle ≃ₜ Angle) :
    ∃ (b : Bool) (f : ℝ → ℝ), Continuous f ∧ StrictMono f ∧
      (∀ t, phase (f t) = turnBack b (e (phase t))) ∧ (∀ t, f (t+2) = f t + 2) := by
  obtain ⟨f,n,c,p,h,j,l⟩ := unit_turn e
  have z := h 0
  rcases j with rfl|rfl <;> norm_num at z h
  · refine ⟨false,f,c,?_,p,h⟩
    exact l.resolve_right (fun k => by linarith [k (show (0:ℝ) < 2 by norm_num)])
  have w := l.resolve_left (fun k => by linarith [k (show (0:ℝ) < 2 by norm_num)])
  refine ⟨true,fun x => -f x,c.neg,fun _ _ a => neg_lt_neg (w a),?_,?_⟩
  · intro x
    exact congrArg Neg.neg (p x)
  intro x
  linarith [h x]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
