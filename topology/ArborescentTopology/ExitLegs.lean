import ArborescentTopology.ExitStar

/-!
# Four signed coordinate directions and the arms of a marked crossing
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

variable {f : ℝ → Plane} {d t : ℝ} {Q : Plane → Plane} {U : Set Plane}

variable {α : Type} {A : α → ℝ → Plane} {D : α → Plane} {T : α → ℝ}
    {W : α → I → Angle} {i j : α}

open Flatten

def point (z : Angle) (o : Bool) (t : ℝ) := z + phase (sign o*t)

theorem point_cont (z : Angle) (o) : Continuous (point z o) :=
  continuous_const.add (phase_quotient.continuous.comp (continuous_const.mul continuous_id))

theorem point_zero (z : Angle) (o) : point z o 0 = z :=
  by simp [point,show phase 0 = 0 from rfl]

def along (F : Angle → Space) (m : α → Angle) (k : α × Bool) (t : ℝ) :=
  (F (point (m k.1) k.2 t)).1

theorem along_cont {F : Angle → Space} (c : Continuous F) (m : α → Angle)
    (k : α × Bool) : Continuous (along F m k) := c.fst.comp (point_cont _ _)

def axes (k : Bool × Bool) := Sense.line k.1 (sign k.2)

theorem axes_ne (i) : axes i ≠ 0 := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [axes,Sense.line,sign,Prod.ext_iff]

theorem axes_distinct : Function.Injective (arg ∘ axes) := by
  intro i j h
  have b := congrArg vector h
  rw [Function.comp_apply,Function.comp_apply,arg_eq (axes_ne _),arg_eq (axes_ne _)] at b
  rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;>
    norm_num [unitVec,axes,sign,Sense.line,SumBall.norm] at b <;> rfl

theorem scaled_arg (h : x ≠ 0) (k : 0 < r) : arg (r • x) = arg x := by
  have l := mul_pos k (norm_pos h)
  have e : Winding.ray (r*SumBall.norm x) (arg x) =
      r • Winding.ray (SumBall.norm x) (arg x) := by ext <;> simp [Winding.ray,mul_assoc]
  rw [recover h] at e
  rw [← e,arg_ray l]

theorem along_axis {F : Angle → Space} {m : Bool → Angle} {k : Bool × Bool}
    (l : Directed Q F (m k.1) k.1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Q (along F m k t) ≠ 0 ∧
      arg (Q (along F m k t)) = arg (axes k) := by
  have q : Continuous (fun t : ℝ => sign k.2*t) := by fun_prop
  have v := q.tendsto 0
  rw [mul_zero] at v
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (v.eventually l)] with t a b
  have g : sign k.2 ≠ 0 := by cases k.2 <;> norm_num [sign]
  obtain ⟨y,e,w⟩ := b
  have j := w (mul_ne_zero g (ne_of_gt a))
  have p : 0 < sign k.2 * y :=
    pos_of_mul_pos_right (show 0 < t*(sign k.2*y) by linarith) (le_of_lt a)
  have z : Q (along F m k t) = (sign k.2 * y) • axes k := by
    refine e.trans ?_
    unfold axes
    cases k.1 <;> cases k.2 <;> simp [Sense.line,sign]
  rw [z]
  exact ⟨smul_ne_zero p.ne' (axes_ne k),scaled_arg (axes_ne k) p⟩

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
