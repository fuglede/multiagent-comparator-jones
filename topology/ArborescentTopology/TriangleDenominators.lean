import ArborescentTopology.FiniteTriple

/-!
# The only coprime nonsingular spherical triple is 2,3,5
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

open Assembly Jones.Arborescent.Tree

theorem upper_angle {n k : ℕ} (a : k ≤ n) (p : 0 < k) :
    angle n ≤ Real.pi / k :=
  div_le_div_of_nonneg_left Real.pi_pos.le (by exact_mod_cast p) (by exact_mod_cast a)

theorem angle_order {a b c : ℕ} (m : 2 ≤ a) (l : a < b) (r : b < c)
    (u : a = 2 → b % 2 ≠ 0) (v : a = 2 → c % 2 ≠ 0)
    (h : ¬ Hyperbolic a b c) : a = 2 ∧ b = 3 ∧ c = 5 := by
  unfold Hyperbolic at h
  have x : a = 2 := by
    by_contra e
    have d := upper_angle (show 3 ≤ a by omega) (by decide)
    have f := upper_angle (show 3 ≤ b by omega) (by decide)
    have g := upper_angle (show 4 ≤ c by omega) (by decide)
    norm_num at d f g
    linarith [Real.pi_pos]
  have d := upper_angle m (by decide)
  have y : b = 3 := by
    by_contra e
    have f := upper_angle (show 5 ≤ b by have := u x; omega) (by decide)
    have g := upper_angle (show 5 ≤ c by have := u x; omega) (by decide)
    norm_num at d f g
    linarith [Real.pi_pos]
  refine ⟨x,y,?_⟩
  by_contra e
  have f := upper_angle (show 3 ≤ b by omega) (by decide)
  have g := upper_angle (show 7 ≤ c by have := v x; omega) (by decide)
  norm_num at d f g
  linarith [Real.pi_pos]

def Separated (a b : ℤ) := a ≠ b ∧ (a = 2 → b % 2 ≠ 0) ∧ (b = 2 → a % 2 ≠ 0)

theorem primitive_pair {a b : ℤ} (p : Connector.Primitive a b) (h : 2 ≤ a) : Separated a b := by
  obtain ⟨i,j,t⟩ := p
  have e : a ≠ b := by
    rintro rfl
    rw [← mul_add] at t
    rcases t with t|t
    · have := Int.eq_one_or_neg_one_of_mul_eq_one t
      omega
    have := Int.eq_one_or_neg_one_of_mul_eq_neg_one t
    omega
  have o : a%2 ≠ 0 ∨ b%2 ≠ 0 := by
    by_contra! u
    have l : a*i+b*j = 2*((a/2)*i+(b/2)*j) := by
      conv => lhs;rw [show a = 2*(a/2) by omega,show b = 2*(b/2) by omega]
      ring
    rcases t with t|t <;> omega
  unfold Separated
  omega

theorem spherical {v : Vertex} (f : Frame v) (a : 2 ≤ v.a) (b : 2 ≤ v.b) (c : 2 ≤ v.c)
    (h : ¬ Hyperbolic v.b.natAbs v.c.natAbs v.a.natAbs) : Connector.Poincare v := by
  have i : Separated v.a v.b := by
    apply primitive_pair _ a
    rw [f.denoms.1,f.denoms.2.1]
    exact Connector.slots _ _ f.c.x (by rw [← f.wa];exact f.a.unit)
  have j : Separated v.b v.c := by
    apply primitive_pair _ b
    rw [f.denoms.2.1,f.denoms.2.2]
    exact Connector.slots _ _ f.a.x (by rw [← f.wb];exact f.b.unit)
  have k : Separated v.c v.a := by
    apply primitive_pair _ c
    rw [f.denoms.2.2,f.denoms.1]
    exact Connector.slots _ _ f.b.x (by rw [← f.wc];exact f.c.unit)
  unfold Separated at i j k
  unfold Connector.Poincare
  have l : v.a < v.b ∧ v.b < v.c ∨ v.a < v.c ∧ v.c < v.b ∨
      v.b < v.a ∧ v.a < v.c ∨ v.b < v.c ∧ v.c < v.a ∨
      v.c < v.a ∧ v.a < v.b ∨ v.c < v.b ∧ v.b < v.a := by omega
  unfold Hyperbolic at h
  rcases l with l|l|l|l|l|l
  · have := angle_order (a := v.a.natAbs) (b := v.b.natAbs) (c := v.c.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Hyperbolic; linarith)
    omega
  · have := angle_order (a := v.a.natAbs) (b := v.c.natAbs) (c := v.b.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Hyperbolic; linarith)
    omega
  · have := angle_order (a := v.b.natAbs) (b := v.a.natAbs) (c := v.c.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Hyperbolic; linarith)
    omega
  · have := angle_order (a := v.b.natAbs) (b := v.c.natAbs) (c := v.a.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Hyperbolic; linarith)
    omega
  · have := angle_order (a := v.c.natAbs) (b := v.a.natAbs) (c := v.b.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Hyperbolic; linarith)
    omega
  · have := angle_order (a := v.c.natAbs) (b := v.b.natAbs) (c := v.a.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Hyperbolic; linarith)
    omega

end Jones.Arborescent.Pillow.Geometry.Triangle
