import ArborescentTopology.ExitJunction

/-!
# Moving any two distinct radial directions to any other ordered pair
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

def interpolate (u v : Angle) (t : I) := u + phase (t.val*CircuitOrder.dist u v)

theorem interpolate_cont (u v) : Continuous (interpolate u v) :=
  continuous_const.add (phase_quotient.continuous.comp (continuous_subtype_val.mul continuous_const))

theorem double_sweep {A B : Unit × Bool → Angle} (p : Function.Injective A)
    (q : Function.Injective B) :
    ∃ W : Unit × Bool → I → Angle, (∀ i, Continuous (W i)) ∧ (∀ i, W i 0 = A i) ∧
      (∀ i, W i 1 = B i) ∧ ∀ t, Function.Injective (fun i => W i t) := by
  let L := ((),false)
  let R := ((),true)
  have e : L ≠ R := by simp [L,R]
  let g := interpolate (A L) (B L)
  let a := CircuitOrder.dist (A L) (A R)
  let b := CircuitOrder.dist (B L) (B R)
  let d (t : I) := (1-t.val)*a+t.val*b
  have g₀ : g 0 = A L := by simp [g,interpolate,show phase 0 = 0 from rfl]
  have g₁ : g 1 = B L := by simp [g,interpolate,value]
  have x : a ∈ Ioo (0:ℝ) 2 := ⟨CircuitOrder.positive _ _,short (p.ne e)⟩
  have y : b ∈ Ioo (0:ℝ) 2 := ⟨CircuitOrder.positive _ _,short (q.ne e)⟩
  have k (t) : d t ∈ Ioo (0:ℝ) 2 := by
    rcases t.prop.1.eq_or_lt with l|l
    · simpa [d,← l] using x
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.prop.2) x.1.le)
      (mul_pos l y.1),by unfold d;nlinarith [mul_nonneg (sub_nonneg.mpr t.prop.2) (sub_nonneg.mpr x.2.le),mul_pos l (sub_pos.mpr y.2)]⟩
  let W (i : Unit × Bool) (t : I) := if i.2 then g t + phase (d t) else g t
  refine ⟨W,?_,?_,?_,?_⟩
  · intro i
    have j : Continuous g := interpolate_cont _ _
    have r : Continuous d := by unfold d;fun_prop
    cases i with | mk a b =>
      cases b
      · exact j
      exact j.add (phase_quotient.continuous.comp r)
  · rintro ⟨⟨⟩,_|_⟩ <;> simp [W,g₀,d,a,value,L,R]
  · rintro ⟨⟨⟩,_|_⟩ <;> simp [W,g₁,d,b,value,L,R]
  intro t
  have m : W L t ≠ W R t := distinct _ ⟨_,k t⟩
  rintro ⟨⟨⟩,_|_⟩ ⟨⟨⟩,_|_⟩ h
  · rfl
  · exact (m h).elim
  · exact (m h.symm).elim
  rfl

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
