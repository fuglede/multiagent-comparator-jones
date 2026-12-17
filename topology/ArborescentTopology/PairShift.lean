import ArborescentTopology.PairPath

/-!
# Directions and local order under permutations and traversal reversal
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

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

def undo (π : Equiv.Perm Bool) (v : Bool → Bool) := relabel π.symm (v ∘ π.symm)

theorem relabel_undo (π v x) : relabel π v (undo π v x) = x := by
  simp [undo,relabel,byCircle,turnBack_twice]

theorem undo_relabel (π v x) : undo π v (relabel π v x) = x := by
  simp [undo,relabel,byCircle,turnBack_twice]

theorem relabel_cont (π v) : Continuous (relabel π v) :=
  continuous_prod_of_discrete_left.mpr fun b =>
    (continuous_const (y:=π b)).prodMk (turnBack (v b)).continuous

def directedTime (b : Bool) (s : ℝ) : ℝ := if b then -s else s

theorem directedTime_mem (b) (h : s ∈ Ioo (-r) r) : directedTime b s ∈ Ioo (-r) r := by
  cases b
  · exact h
  exact ⟨neg_lt_neg h.2,by simpa [directedTime] using neg_lt_neg h.1⟩

theorem relabel_shift (π v x t) :
    relabel π v (shift x t) = shift (relabel π v x) (directedTime (v x.1) t) := by
  refine Prod.ext rfl ?_
  change turnBack (v x.1) (x.2+phase t) = turnBack (v x.1) x.2 + phase (directedTime (v x.1) t)
  cases v x.1
  · rfl
  exact neg_add _ _

theorem Travels.turn {f : ℝ → ℝ} (h : Travels f r b) (i : Bool) :
    Travels (f ∘ directedTime i) r (b ^^ i) := by
  cases i
  · rw [Bool.xor_false]
    exact h
  have z {x y : ℝ} (e : x < y) : directedTime true y < directedTime true x := neg_lt_neg e
  cases b <;> simp only [Travels,Bool.false_eq_true,ite_true,ite_false,Bool.false_xor,
    Bool.true_xor,Bool.not_true] at h ⊢ <;>
    exact fun _ a _ d e => h (directedTime_mem true d) (directedTime_mem true a) (z e)

theorem travel_relabel (π v x s) :
    alongAxis (G ∘ relabel π v) x s =
      alongAxis G (relabel π v x) s ∘ directedTime (v x.1) := by
  funext t
  simp only [alongAxis,Function.comp_apply,relabel_shift]

theorem LocalOrder.relabel (p : LocalOrder G) (π v) : LocalOrder (G ∘ Sampling.relabel π v) := by
  intro x
  obtain ⟨r,k,b,m⟩ := p (Sampling.relabel π v x)
  refine ⟨r,k,b ^^ v x.1,?_⟩
  rw [travel_relabel,travel_relabel]
  exact m.imp (fun h => h.turn _) (fun h => h.turn _)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
