import ArborescentTopology.ExitExterior

/-!
# Factoring an inverted chord into a reflection and two nonzero multipliers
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

def product (x y : Plane) := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

theorem product_cont : Continuous (Function.uncurry product) := by
  unfold Function.uncurry product
  fun_prop

theorem product_ne (p : x ≠ 0) (q : y ≠ 0) : product x y ≠ 0 := by
  have v : square (product x y) = square x * square y := by unfold square product;ring
  intro e
  rw [e,show square 0 = 0 by norm_num [square]] at v
  exact (mul_pos (square_pos p) (square_pos q)).ne v

def reflect (x : Plane) := (-x.1,x.2)

theorem reflect_sub (x y : Plane) : reflect (x-y) = reflect x - reflect y := by
  ext <;> simp [reflect,add_comm,sub_eq_add_neg]

theorem reflect_ne (h : x ≠ 0) : reflect x ≠ 0 := by
  intro e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact h (Prod.ext (neg_eq_zero.mp a) b)

theorem product_inverse (p : x ≠ 0) (q : y ≠ 0) :
    product x (product y (reflect (x-y))) =
      (square x*square y) • (invert x - invert y) := by
  have := square_pos p
  have := square_pos q
  ext <;> simp only [product,reflect,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    invert,divide,smul_eq_mul] <;> field_simp <;> unfold square <;> ring

def side (x : Plane) := if x.1 < 0 then ((-1:ℝ), (0:ℝ)) else (1,0)

theorem side_unit (x y) : product (side x) (product (side x) y) = y := by
  unfold side
  split <;> simp [product]

theorem side_segment (p : x ≠ 0) (t : I) : Sense.mix t (side x) x ≠ 0 := by
  by_cases k : t = 1
  · rw [k,Sense.mix_one]
    exact p
  have v : t.val < 1 := t.prop.2.lt_of_ne (fun h => k (Subtype.ext h))
  intro e
  have g : (1-t.val)*(side x).1 + t.val*x.1 = 0 := congrArg Prod.fst e
  unfold side at g
  split at g <;> dsimp at g <;> nlinarith [t.prop.1]

def stable (x y : Plane) := ∀ t, Sense.mix t (side x) y ≠ 0

theorem stable_near (p : x ≠ 0) : ∀ᶠ y in 𝓝 x, stable x y := by
  apply Bracket.Model.Ribbon.uniform_test
  intro t
  have c : Continuous (fun z : I × Plane => Sense.mix z.1 (side x) z.2) := by
    unfold Sense.mix;fun_prop
  exact (c.tendsto (t,x)).eventually (isOpen_compl_singleton.eventually_mem (side_segment p t))

theorem invert_inj (p : x ≠ 0) (q : y ≠ 0) (g : invert x = invert y) : x = y := by
  by_contra h
  have n := product_ne p (product_ne q (reflect_ne (sub_ne_zero.mpr h)))
  rw [product_inverse p q,g,sub_self,smul_zero] at n
  exact n rfl

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
