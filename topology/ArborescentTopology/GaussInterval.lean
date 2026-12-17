import ArborescentTopology.WindowCancel

/-!
# A lifted interval of the source circle gives a consecutive run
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

variable [Fintype α] [Fintype β] {f : α → β} {z : α × Bool → Source} {w : β × Bool → Source}
    {y : α × Bool} {c d : β → Bool}

open CircuitOrder

theorem RunIn.of_closed (p : Function.Injective w) (a : Function.Injective f)
    (e : w ∘ strandMap f = z) (m : ∀ i, (z i).1 = b)
    (t : ∀ x, x ≠ y → order w (strandMap f x) ∈ range (strandMap f)) :
    RunIn f z w y := by
  subst z
  have g := order_spec (p.comp (strandMap_inj a))
  have h := order_spec p
  refine ⟨a,fun x d => ?_⟩
  obtain ⟨i,u⟩ := t x d
  rw [← u]
  apply p
  have j := fun i => (m i).trans (m x).symm
  have l := (h (strandMap f x)).2 _ (j (order (w ∘ strandMap f) x))
  rw [← u] at l
  have r := (g x).2 i (j i)
  have s := congrArg phase (le_antisymm l r)
  rw [CircuitOrder.value,CircuitOrder.value] at s
  exact Prod.ext ((m i).trans (m _).symm) (sub_left_inj.mp s)

omit [Fintype α] in
theorem next_lift {o : Source} {t r : ℝ} {a d : β × Bool}
    (p : Function.Injective w) (e : w a = shift o t) (u : w d = shift o r)
    (l : t < r) (v : r ≤ t+2) :
    ∃ k ∈ Ioc t r, w (order w a) = shift o k := by
  have f : (w d).1 = (w a).1 := by rw [u,e];rfl
  have s := (order_spec p a).2 d f
  have g : CircuitOrder.dist (w a).2 (w d).2 = r - t := by
    refine CircuitOrder.unique (sub_pos.mpr l) (by linarith) ?_
    rw [e,u]
    change phase r - phase t = (o.2 + phase r) - (o.2 + phase t)
    abel
  rw [g] at s
  refine ⟨t + CircuitOrder.dist (w a).2 (w (order w a)).2,
    ⟨lt_add_of_pos_right _ (CircuitOrder.positive _ _),by linarith⟩,?_⟩
  refine Prod.ext (by rw [(order_spec p a).1,e];rfl) ?_
  change _ = o.2 + (phase t + phase (CircuitOrder.dist _ _))
  rw [CircuitOrder.value,← add_assoc,← show (w a).2 = o.2 + phase t from congrArg Prod.snd e]
  abel

theorem run_between (p : Function.Injective w) (a : Function.Injective f)
    (e : w ∘ strandMap f = z) {o : Source} {g : α × Bool → ℝ}
    (l : ∀ i, z i = shift o (g i)) (m : ∀ i, g i ≤ g y)
    (r : ∀ i, g y ≤ g i + 2)
    (u : ∀ x k, k ∈ Ioc (g x) (g y) → ∀ j, w j = shift o k → j ∈ range (strandMap f)) :
    RunIn f z w y := by
  refine RunIn.of_closed p a e (b:=o.1) (fun i => by rw [l];rfl) ?_
  intro x h
  have t (i) : w (strandMap f i) = shift o (g i) := (congrFun e i).trans (l i)
  have d : g x < g y := (m x).lt_of_ne fun v =>
    h (strandMap_inj a (p ((t x).trans (by rw [v,← t]))))
  obtain ⟨k,b,j⟩ := next_lift p (t x) (t y) d (r x)
  exact u _ k b _ j

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
