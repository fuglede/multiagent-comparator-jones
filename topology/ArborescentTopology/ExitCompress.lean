import ArborescentTopology.ExitInverse

/-!
# Compressing a planar coordinate into the open square without reversing it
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

def compress (x : Plane) := divide x (1+LocalCrossing.weight x)

theorem weight_cont : Continuous LocalCrossing.weight := by unfold LocalCrossing.weight;fun_prop

theorem weight_scale (h : 0 < r) (x : Plane) : LocalCrossing.weight (r • x) = r*LocalCrossing.weight x := by
  simp [LocalCrossing.weight,abs_mul,abs_of_pos h,mul_max_of_nonneg _ _ h.le]

theorem compression (c : Continuous F) (i : Function.Injective F) :
    Degree F (compress ∘ F) 1 := by
  let d (t : I) (x : Plane) := 1+t.val*LocalCrossing.weight x
  have p (t u) : 0 < d t (F u) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg t.prop.1 ((abs_nonneg _).trans (le_max_left _ _)))
  let B (t) (u) := divide (F u) (d t (F u))
  have a : Continuous (Function.uncurry B) := by
    apply divide_cont (c.comp continuous_snd) _ (fun x => p x.1 x.2)
    exact continuous_const.add (continuous_fst.subtype_val.mul
      ((weight_cont.comp c).comp continuous_snd))
  have j (t) : Function.Injective (B t) := by
    intro x y g
    obtain ⟨r,k,l,u⟩ := divide_eq (p t x) (p t y) g
    unfold d at u
    rw [l,weight_scale k] at u
    have e : r = 1 := by linarith
    exact i (by rw [l,e,one_smul])
  have b : B 0 = F := by funext u; simp [B,d,divide]
  have z : B 1 = compress ∘ F := by funext u; simp [B,d,compress]
  have q := deform a j
  rwa [b,z] at q

def read (p x : Plane) := divide (decode p x).1 (gauge (decode p x))

theorem compute (h : axial x ≠ 0) (p : Plane) :
    read p x = compress (divide (decode p x).1 |axial x|) := by
  have k := abs_pos.mpr h
  have v : LocalCrossing.weight (divide (decode p x).1 |axial x|) =
      LocalCrossing.weight (decode p x).1 / |axial x| := by
    simp only [LocalCrossing.weight,divide,abs_div,abs_abs,max_div_div_right k.le]
  have e : gauge (decode p x) = |axial x| *
      (1+LocalCrossing.weight (divide (decode p x).1 |axial x|)) := by
    rw [v,mul_add,mul_one,mul_div_cancel₀ _ k.ne',add_comm]
    rfl
  rw [read,e,compress]
  simp only [divide,div_mul_eq_div_div]

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
