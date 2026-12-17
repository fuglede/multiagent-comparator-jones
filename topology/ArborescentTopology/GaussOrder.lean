import ArborescentTopology.GridResolve

/-!
# Invariance of the crossing network under preservation of component orders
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

open Screen.Bracket Screen.Bracket.Model

variable {α β ι : Type} {S : Set Bool} {b : Bool} {g : α → Source} {π τ : Equiv.Perm α}

open CircuitOrder

variable {x y z u v w : ℝ} {h : α → Source}

theorem dist_formula (a : x ∈ Ico (0:ℝ) 2) (b : y ∈ Ico (0:ℝ) 2) :
    CircuitOrder.dist (phase x) (phase y) = (if x < y then y else y+2) - x := by
  split
  · exact CircuitOrder.length ‹_› (by linarith [a.1,b.2])
  apply CircuitOrder.unique (by linarith [a.2,b.1]) (by linarith)
  change phase (y+2) - phase x = _
  rw [show phase (y+2) = phase y from AddCircle.coe_add_period ..]

def InFront (x y z : ℝ) :=
  if x < y then x < z → ¬z < y else ¬x < z ∧ ¬z < y

theorem inFront (a : x ∈ Ico (0:ℝ) 2) (b : y ∈ Ico (0:ℝ) 2) (c : z ∈ Ico (0:ℝ) 2) :
    CircuitOrder.dist (phase x) (phase y) ≤ CircuitOrder.dist (phase x) (phase z) ↔
      InFront x y z := by
  rw [dist_formula a b,dist_formula a c,sub_le_sub_iff_right,InFront]
  by_cases l : x < y <;> by_cases k : x < z <;> simp [l,k] <;> linarith [c.1,c.2,b.1,b.2]

def SameOrder (g h : α → Source) :=
  (∀ i, (g i).1 = (h i).1) ∧ ∀ i j k, (g j).1 = (g i).1 → (g k).1 = (g i).1 →
    (CircuitOrder.dist (g i).2 (g j).2 ≤ CircuitOrder.dist (g i).2 (g k).2 ↔
      CircuitOrder.dist (h i).2 (h j).2 ≤ CircuitOrder.dist (h i).2 (h k).2)

theorem same_order {f t : α → ℝ} (a : ∀ i, (g i).1 = (h i).1)
    (b : ∀ i, f i ∈ Ico 0 2 ∧ phase (f i) = (g i).2)
    (c : ∀ i, t i ∈ Ico 0 2 ∧ phase (t i) = (h i).2)
    (d : ∀ i j, (g i).1 = (g j).1 → (f i < f j ↔ t i < t j)) : SameOrder g h := by
  refine ⟨a,?_⟩
  intro i j k m n
  rw [← (b i).2,← (b j).2,← (b k).2,← (c i).2,← (c j).2,← (c k).2,
    inFront (b i).1 (b j).1 (b k).1,inFront (c i).1 (c j).1 (c k).1]
  simp only [InFront,d i j m.symm,d i k n.symm,d k j (n.trans m.symm)]

theorem SameOrder.pull (e : SameOrder g h) (f : β → α) : SameOrder (g ∘ f) (h ∘ f) :=
  ⟨fun i => e.1 (f i),fun _ _ _ a b => e.2 _ _ _ a b⟩

theorem SameOrder.equal [Finite α] (e : SameOrder g h) (p : Function.Injective g)
    (q : Function.Injective h) : order g = order h := by
  refine Follows.unique (g:=h) ?_ (order_spec q) q
  intro i
  have b := (order_spec p) i
  refine ⟨(e.1 _).symm.trans (b.1.trans (e.1 _)),fun j w => ?_⟩
  have t := (e.1 _).trans (w.trans (e.1 _).symm)
  exact (e.2 i _ _ b.1 t).mp (b.2 j t)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
