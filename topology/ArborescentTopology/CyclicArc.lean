import ArborescentTopology.CyclicStep

/-!
# Intervals of one full traversal between consecutive marked parameters
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding

namespace CircuitOrder

variable {α : Type} {x y z : Angle} {t a b : ℝ} {g : α → Angle}

variable {f : α → α}

def Arc (g : α → Angle) (i j : α) (a b : ℝ) :=
  phase a = g i ∧ phase b = g j ∧ a < b ∧ b < a+2 ∧
    ∀ t ∈ Set.Ioo a b, ∀ k, phase t ≠ g k

theorem Next.arc [Nontrivial α] (h : Next g f) (w : Function.Injective g) (i) :
    ∃ a b, Arc g i (f i) a b := by
  obtain ⟨a,t⟩ := phase_quotient.surjective (g i)
  obtain ⟨j,v⟩ := exists_ne i
  have p := (h i j).trans_lt (short (w.ne v.symm))
  let b := a + dist (g i) (g (f i))
  have u : b < a+2 := add_lt_add_right p _
  refine ⟨a,b,t,reach t _,lt_add_of_pos_right _ (positive _ _),u,?_⟩
  rintro r ⟨l,m⟩ k e
  have s := length l (m.trans u).le
  rw [t,e] at s
  unfold b at m
  linarith [h i k]

theorem between {i j} (h : Arc g i j a b) :
    z ∈ Winding.gap a b ↔ dist (g i) z < dist (g i) (g j) := by
  obtain ⟨r,s,l,u,_⟩ := h
  have v := length l u.le
  rw [r,s] at v
  constructor
  · rintro ⟨t,⟨k,d⟩,rfl⟩
    rw [v,← r,length k (d.trans u).le]
    linarith
  intro t
  exact ⟨_,⟨lt_add_of_pos_right a (positive (g i) z),by linarith⟩,reach r _⟩

theorem covers [Finite α] [Nonempty α] (f : α → α) (x : Angle) :
    ∃ i, dist (g i) x ≤ dist (g i) (g (f i)) := by
  obtain ⟨i,t⟩ := Finite.exists_min (fun i => dist (g i) x)
  refine ⟨i,?_⟩
  by_contra! h
  have v := subtract h
  linarith [t (f i),positive (g i) (g (f i))]

theorem inside [Finite α] [Nonempty α] (f : α → α) (h : ∀ i, x ≠ g i) :
    ∃ i, dist (g i) x < dist (g i) (g (f i)) := by
  obtain ⟨i,v⟩ := covers (g := g) f x
  refine ⟨i,v.lt_of_ne fun e => ?_⟩
  have t := congrArg phase e
  rw [value,value] at t
  exact h _ (sub_left_inj.mp t)

end CircuitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
