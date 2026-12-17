import ArborescentTopology.ExitTurns

/-!
# Simultaneously sweeping the visible directions without collisions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {F G : Angle → Plane} {l : Pairs → ℝ}

structure Compared (F G : Angle → Plane) (l : Pairs → ℝ) : Prop where
  left : Continuous F
  right : Continuous G
  inj : Function.Injective F
  inj' : Function.Injective G
  cont : Continuous l
  phases : ∀ p, phase (l p) = correction F G p

theorem Compared.spin_eq (c : Compared F G l) (a : Clear F u) (b : Clear G u)
    (e : Clear F v) (f : Clear G v) (k : u ≠ v) :
    spin F G l u - spin F G l v = CircuitOrder.dist (arg (F u)) (arg (F v)) -
      CircuitOrder.dist (arg (G u)) (arg (G v)) := by
  have t {u v} := @fixed_spin u v F G l c.inj c.inj' c.left c.right c.cont c.phases
  have j : l ⟨(v,u),k.symm⟩ = l ⟨(u,v),k⟩ :=
    same_lift c.inj c.inj' c.cont c.phases ⟨(u,v),k⟩
  rw [← t a b k,← t e f k.symm]
  simp only [defect,j]
  linarith [a.arc_swap e c.inj k,b.arc_swap f c.inj' k]

def sweep (F G : Angle → Plane) (l : Pairs → ℝ) (u : Angle) (t : I) :=
  arg (F u) + phase (t.val * spin F G l u)

theorem Compared.ends (c : Compared F G l) (u : Angle) :
    sweep F G l u 0 = arg (F u) ∧ sweep F G l u 1 = arg (G u) := by
  have v : phase (spin F G l u) = arg (G u)-arg (F u) := defect_phase c.phases _
  simp [sweep,v,show phase 0 = 0 from rfl]

theorem Compared.sweep_dist (c : Compared F G l) (a : Clear F u) (b : Clear G u)
    (e : Clear F v) (f : Clear G v) (k : u ≠ v) (t : I) :
    CircuitOrder.dist (sweep F G l u t) (sweep F G l v t) =
      (1-t.val)*CircuitOrder.dist (arg (F u)) (arg (F v)) +
      t.val*CircuitOrder.dist (arg (G u)) (arg (G v)) := by
  have z := c.spin_eq a b e f k
  generalize ha : CircuitOrder.dist (arg (F u)) (arg (F v)) = x at *
  generalize hb : CircuitOrder.dist (arg (G u)) (arg (G v)) = y at *
  have p := sub_nonneg.mpr t.prop.2
  have q := t.prop.1
  have X : x ∈ Ioo (0:ℝ) 2 := ha ▸ ⟨CircuitOrder.positive _ _,short (a.distinct e c.inj k)⟩
  have Y : y ∈ Ioo (0:ℝ) 2 := hb ▸ ⟨CircuitOrder.positive _ _,short (b.distinct f c.inj' k)⟩
  apply CircuitOrder.unique
  · rcases q.eq_or_lt with h|h
    · simpa [← h] using X.1
    exact add_pos_of_nonneg_of_pos (mul_nonneg p X.1.le) (mul_pos h Y.1)
  · nlinarith [mul_nonneg p (sub_nonneg.mpr X.2.le),mul_nonneg q (sub_nonneg.mpr Y.2.le)]
  rw [show (1-t.val)*x+t.val*y = x + (t.val*spin F G l v-t.val*spin F G l u)
      by linear_combination t.val*z]
  change phase x + (phase _ - phase _) = _
  rw [← ha,value,sweep,sweep]
  abel

theorem Compared.separate (c : Compared F G l) (a : Clear F u) (b : Clear G u)
    (e : Clear F v) (f : Clear G v) (k : u ≠ v) (t : I) :
    sweep F G l u t ≠ sweep F G l v t := by
  intro m
  have g := c.sweep_dist a b e f k t
  rw [m] at g
  have h (z) : CircuitOrder.dist z z = 2 := CircuitOrder.unique (by norm_num) le_rfl
    (by rw [sub_self];exact phase_iff.mpr ⟨1,by norm_num⟩)
  rw [h] at g
  have p := short (a.distinct e c.inj k)
  have q := short (b.distinct f c.inj' k)
  rcases t.prop.1.eq_or_lt with l|l
  · rw [← l] at g;linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr t.prop.2) (sub_nonneg.mpr p.le),
    mul_pos l (sub_pos.mpr q)]

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
