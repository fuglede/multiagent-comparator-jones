import ArborescentTopology.BendHeight

/-!
# Radial homeomorphisms interpolating prescribed lengths
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

variable {x y : Plane} {a b r : ℝ} {f g : I → Plane} {t : I}

def Compatible (a b : ℝ) := (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)

theorem Compatible.symm (p : Compatible a b) : Compatible b a :=
  p.imp And.symm And.symm

def size (a b r : ℝ) := if a ≤ r then r-a+b else r*b/a

theorem size_same (h : 0 ≤ r) : size a a r = r := by
  unfold size
  split_ifs with l
  · ring
  exact mul_div_cancel_right₀ _ (h.trans_lt (lt_of_not_ge l)).ne'

theorem size_eq : size a b a = b := by simp [size]

theorem size_zero (p : Compatible a b) : size a b 0 = 0 := by
  rcases p with ⟨rfl,rfl⟩|⟨u,v⟩
  · simp [size]
  simp [size,not_le.mpr u]

theorem size_pos (p : Compatible a b) (h : 0 < r) : 0 < size a b r := by
  rcases p with ⟨rfl,rfl⟩|⟨u,v⟩
  · simpa [size,h.le]
  unfold size
  split_ifs with l
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr l) v
  exact div_pos (mul_pos h v) u

theorem size_nonneg (p : Compatible a b) (h : 0 ≤ r) : 0 ≤ size a b r := by
  rcases h.eq_or_lt with rfl|v
  · exact (size_zero p).ge
  exact (size_pos p v).le

theorem size_inv (p : Compatible a b) (h : 0 ≤ r) : size b a (size a b r) = r := by
  rcases p with ⟨rfl,rfl⟩|⟨u,v⟩
  · simp [size,h]
  by_cases k : a ≤ r
  · rw [size.eq_def a b r,ite_eq_left k,size,ite_eq_left (by linarith)]
    ring
  have w : r*b/a < b := (div_lt_iff₀ u).mpr (by nlinarith)
  rw [size.eq_def a b r,ite_eq_right k,size,ite_eq_right w.not_ge]
  field_simp

theorem size_bounds (p : Compatible a b) (h : 0 ≤ r) :
    r - a ≤ size a b r ∧ size a b r ≤ r + b := by
  rcases p with ⟨rfl,rfl⟩|⟨u,v⟩
  · simp [size,h]
  unfold size
  split_ifs with l
  · constructor <;> linarith
  exact ⟨(sub_nonpos.mpr (le_of_not_ge l)).trans (div_nonneg (mul_nonneg h v.le) u.le),
    (div_le_iff₀ u).mpr (by nlinarith)⟩

theorem size_formula (h : 0 < a) :
    size a b r = max (r-a) 0 + min r a * b / a := by
  unfold size
  split_ifs with k
  · rw [max_eq_left (sub_nonneg.mpr k),min_eq_right k,mul_div_cancel_left₀ _ h.ne']
  have v := le_of_not_ge k
  rw [max_eq_right (sub_nonpos.mpr v),min_eq_left v,zero_add]

theorem size_cont {X : Type} [TopologicalSpace X] {a b r : X → ℝ}
    (c : Continuous a) (d : Continuous b) (e : Continuous r)
    (p : ∀ x, Compatible (a x) (b x)) (h : ∀ x, 0 ≤ r x) :
    Continuous (fun x => size (a x) (b x) (r x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases p x with ⟨u,v⟩|⟨u,v⟩
  · have l := (e.sub c).tendsto x
    have m := (e.add d).tendsto x
    simp only [Pi.sub_apply,Pi.add_apply,u,v,sub_zero,add_zero] at l m
    unfold ContinuousAt
    dsimp only
    rw [u,v,size_same (h _)]
    exact l.squeeze m (fun y => (size_bounds (p y) (h y)).1)
      (fun y => (size_bounds (p y) (h y)).2)
  have k : ContinuousAt (fun y => max (r y - a y) 0 + min (r y) (a y) * b y / a y) x :=
    by fun_prop (disch := exact u.ne')
  apply k.congr
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds u)] with y j
  exact (size_formula j).symm

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
