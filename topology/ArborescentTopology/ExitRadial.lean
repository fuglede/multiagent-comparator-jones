import ArborescentTopology.ExitDegree

/-!
# Injectivity and angular change for radial deformations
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

def divide (x : Plane) (a : ℝ) := (x.1/a,x.2/a)

theorem divide_eq (c : 0 < a) (d : 0 < b) (h : divide x a = divide y b) :
    ∃ r : ℝ, 0 < r ∧ y = r • x ∧ b = r*a := by
  refine ⟨_,div_pos d c,?_,(div_mul_cancel₀ _ c.ne').symm⟩
  have v : x.1/a = y.1/b := congrArg Prod.fst h
  have w : x.2/a = y.2/b := congrArg Prod.snd h
  ext
  · rw [Prod.smul_fst,smul_eq_mul,div_mul_eq_mul_div,mul_comm,← div_mul_eq_mul_div,v,
      div_mul_cancel₀ _ d.ne']
  rw [Prod.smul_snd,smul_eq_mul,div_mul_eq_mul_div,mul_comm,← div_mul_eq_mul_div,w,
    div_mul_cancel₀ _ d.ne']

theorem deform {B : I → Angle → Plane} (c : Continuous (Function.uncurry B))
    (i : ∀ t, Function.Injective (B t)) : Degree (B 0) (B 1) 1 := by
  have v (t) : Continuous (B t) := c.comp (continuous_const.prodMk continuous_id)
  have w : Degree (B 0) (B 0) 1 :=
    ⟨v _,i _,fun _ => 0,continuous_const,fun z => by simp [show phase 0 = 0 from rfl]⟩
  let A (p : I × Pairs) := difference (B p.1) p.2
  have t : Continuous A :=
    (c.comp (continuous_fst.prodMk continuous_snd.subtype_val.snd)).sub
      (c.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst))
  exact w.homotopy (v _) (i _) t (fun p => difference_ne (i _) _)
    (fun _ => rfl) (fun _ => rfl) (v _) (i _)

def square (x : Plane) := x.1^2+x.2^2

theorem square_cont : Continuous square := by unfold square;fun_prop

theorem square_scale (r : ℝ) (x : Plane) : square (r • x) = r^2*square x := by
  simp [square,mul_add,mul_pow]

theorem square_pos (q : x ≠ 0) : 0 < square x := by
  by_contra! h
  unfold square at h
  apply q
  exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.1]))

theorem divide_cont {X : Type} [TopologicalSpace X] {f : X → Plane} {g : X → ℝ}
    (c : Continuous f) (d : Continuous g) (p : ∀ x, 0 < g x) :
    Continuous (fun x => divide (f x) (g x)) :=
  (c.fst.div d (fun x => (p x).ne')).prodMk (c.snd.div d (fun x => (p x).ne'))

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
