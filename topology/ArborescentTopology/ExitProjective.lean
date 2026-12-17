import ArborescentTopology.ExitRadial

/-!
# Central projection from the two stereographic faces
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

variable {H : Angle → Plane} {m n : ℤ}

open Flatten

def invert (x : Plane) := divide x (square x)

def central (x : Plane) := divide x |axial x|

theorem inside (h : ∀ u, 0 < axial (F u)) (c : Continuous F)
    (i : Function.Injective F) : Degree F (central ∘ F) 1 := by
  let d (t : I) (x : Plane) := (1-t.val*square x)/(1+t.val)
  have w (t : I) : 0 < 1+t.val := add_pos_of_pos_of_nonneg one_pos t.prop.1
  have p (t u) : 0 < d t (F u) := by
    have l := h u
    unfold axial at l
    have b : 0 ≤ square (F u) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have j := mul_le_of_le_one_left b t.prop.2
    exact div_pos (by unfold square at *;linarith) (w t)
  let B (t) (u) := divide (F u) (d t (F u))
  have a : Continuous (Function.uncurry B) := by
    apply divide_cont (c.comp continuous_snd) _ (fun x => p x.1 x.2)
    exact (continuous_const.sub (continuous_fst.subtype_val.mul
      ((square_cont.comp c).comp continuous_snd))).div
        (continuous_const.add continuous_fst.subtype_val) (fun x => (w _).ne')
  have j (t) : Function.Injective (B t) := by
    intro x y g
    obtain ⟨r,k,l,u⟩ := divide_eq (p t x) (p t y) g
    unfold d at u
    rw [l,square_scale,← mul_div_assoc,div_left_inj₀ (w t).ne'] at u
    have b : 0 ≤ square (F x) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have m : (r-1)*(1+t.val*r*square (F x)) = 0 := by linarith
    have := t.prop.1
    have n : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (by positivity))
    exact i (by rw [l,n,one_smul])
  have b : B 0 = F := by funext u; simp [B,d,divide]
  have z : B 1 = central ∘ F := by
    funext u
    rw [Function.comp_apply,central,abs_of_pos (h u)]
    unfold B d
    congr 1
    simp [square,axial];ring
  have q := deform a j
  rwa [b,z] at q

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
