import ArborescentTopology.ExitPairs

/-!
# A continuous real correction of chord angles is symmetric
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

def swap (p : Pairs) : Pairs := ⟨p.val.swap,p.prop.symm⟩

theorem swap_cont : Continuous swap := (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _

def difference (F : Angle → Plane) (p : Pairs) := F p.val.2 - F p.val.1

theorem difference_ne (i : Function.Injective F) (p : Pairs) : difference F p ≠ 0 :=
  sub_ne_zero.mpr (i.ne p.prop.symm)

def correction (F G : Angle → Plane) (p : Pairs) :=
  arg (difference F p) - arg (difference G p)

theorem swap_diff (F) (p : Pairs) : difference F (swap p) = -difference F p := by
  simp [difference,swap]

theorem symmetric (i : Function.Injective F) (j : Function.Injective G)
    (p : Pairs) : correction F G (swap p) = correction F G p := by
  rw [correction,swap_diff,swap_diff,Sense.arg_opposite (difference_ne i _),
    Sense.arg_opposite (difference_ne j _),add_sub_add_right_eq_sub]
  rfl

theorem same_lift (i : Function.Injective F) (j : Function.Injective G)
    (c : Continuous l) (d : ∀ p, phase (l p) = correction F G p) (p : Pairs) :
    l (swap p) = l p := by
  have := pairs_connected
  have b (q : Pairs) : phase (l (swap q)-l q) = 0 := by
    change phase (l (swap q)) - phase (l q) = 0
    rw [d,d,symmetric i j,sub_self]
  have z : l (swap p) - l p = l (swap (swap p)) - l (swap p) :=
    real_unique ((c.comp swap_cont).sub c) b p (swap p)
  change l (swap p) - l p = l p - l (swap p) at z
  linarith

def Clear (F : Angle → Plane) (u : Angle) :=
  F u ≠ 0 ∧ ∀ v, u ≠ v → arg (F v - F u) ≠ arg (F u)

theorem clear_of_outer (i : Function.Injective F) (k : F u ≠ 0)
    (h : ∀ r > SumBall.norm (F u), Winding.ray r (arg (F u)) ∉ range F) :
    Clear F u := by
  refine ⟨k,fun v q e => ?_⟩
  have g : F v ≠ Winding.ray (SumBall.norm (F u)) (arg (F u)) := by
    rw [recover k];exact i.ne q.symm
  obtain ⟨r,l,m⟩ := further g (by rw [recover k];exact e)
  exact h r l ⟨v,m.symm⟩

theorem ray_inj (h : 0 < r) : Function.Injective (Winding.ray r) :=
  Function.LeftInverse.injective (arg_ray h)

theorem ray_clear (h : 0 < r) (u : Angle) : Clear (Winding.ray r) u := by
  refine ⟨Winding.ray_ne h _,fun v a => ?_⟩
  rw [arg_ray h]
  exact (ray_apart a h h.le).2

theorem Clear.distinct (a : Clear F u) (b : Clear F v) (i : Function.Injective F)
    (k : u ≠ v) : arg (F u) ≠ arg (F v) := by
  have g (t w) (c : Clear F t) (d : Clear F w) (l : t ≠ w)
      (e : arg (F t) = arg (F w)) (h : SumBall.norm (F t) ≤ SumBall.norm (F w)) : False := by
    have m : SumBall.norm (F t) < SumBall.norm (F w) := h.lt_of_ne (by
      intro q
      have j := recover c.1
      rw [q,e,recover d.1] at j
      exact l (i j.symm))
    have y : F w - F t =
        Winding.ray (SumBall.norm (F w)-SumBall.norm (F t)) (arg (F t)) := by
      apply sub_eq_iff_eq_add.mpr
      conv_rhs => rhs; rw [← recover c.1]
      rw [← add_ray,sub_add_cancel,e,recover d.1]
    exact c.2 _ l (by rw [y,arg_ray (sub_pos.mpr m)])
  intro q
  exact (le_total _ _).elim (g u v a b k q) (g v u b a k.symm q.symm)

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
