import ArborescentTopology.ExitReflection

/-!
# The sign of circle inversion on any sufficiently small planar curve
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

theorem reflection (c : Continuous F) (i : Function.Injective F) :
    Degree F (reflect ∘ F) (-1) :=
  Degree.coordinates ((Sense.reversed _).mp Sense.mirror) c i

theorem inversion (c : Continuous F) (i : Function.Injective F)
    (h : ∀ u, stable x (F u)) : Degree F (invert ∘ F) (-1) := by
  have n (u) : F u ≠ 0 := by simpa only [Sense.mix_one] using h u 1
  let V (t : I) (u) := Sense.mix t (side x) (F u)
  let d (z : I × Pairs) := 1-z.1.val + z.1.val *
    (square (F z.2.val.2) * square (F z.2.val.1))
  have p (z) : 0 < d z := by
    rcases z.1.prop.1.eq_or_lt with l|l
    · simp [d,← l]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.prop.2)
      (mul_pos l (mul_pos (square_pos (n _)) (square_pos (n _))))
  let A (z : I × Pairs) := (d z)⁻¹ • product (V z.1 z.2.val.2)
    (product (V z.1 z.2.val.1) (reflect (difference F z.2)))
  have a : Continuous (invert ∘ F) :=
    divide_cont c (square_cont.comp c) (fun u => square_pos (n u))
  have b : Function.Injective (invert ∘ F) :=
    fun u v e => i (invert_inj (n u) (n v) e)
  refine (reflection c i).homotopy (A:=A) a b ?_ ?_ ?_ ?_ c i
  · have l : Continuous d := by unfold d;have := square_cont;fun_prop
    have j := l.inv₀ (fun z => (p z).ne')
    apply j.smul
    unfold product V Sense.mix reflect difference
    fun_prop
  · intro z
    exact smul_ne_zero (inv_ne_zero (p z).ne')
      (product_ne (h _ _) (product_ne (h _ _) (reflect_ne (difference_ne i _))))
  · intro z
    simp [A,d,V,Sense.mix_zero,side_unit,difference,reflect_sub]
  intro z
  have t := mul_pos (square_pos (n z.val.2)) (square_pos (n z.val.1))
  simp only [A,d,V,Sense.mix_one,difference,show ((1:I):ℝ)=1 from rfl,sub_self,zero_add,
    one_mul,product_inverse (n _) (n _),inv_smul_smul₀ t.ne',Function.comp_apply]

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
