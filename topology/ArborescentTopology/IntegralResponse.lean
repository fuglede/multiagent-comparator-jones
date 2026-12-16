import ArborescentTopology.RationalPartner

/-!
# Integrality and sign of the normalized two-filling difference
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Periods

theorem product_dvd {a b : ℤ} (h : ∃ i j : ℤ, i*a+j*b = 1) :
    24 ∣ (a^2-1)*(b^2-1) := by
  obtain ⟨i,j,e⟩ := h
  have two : (2:ℤ) ∣ a → (2:ℤ) ∣ b → False := by
    intro l r
    have t := dvd_add (dvd_mul_of_dvd_right l i) (dvd_mul_of_dvd_right r j)
    rw [e] at t
    omega
  have three : (3:ℤ) ∣ a → (3:ℤ) ∣ b → False := by
    intro l r
    have t := dvd_add (dvd_mul_of_dvd_right l i) (dvd_mul_of_dvd_right r j)
    rw [e] at t
    omega
  have d2 (x : ℤ) (q : ¬ 2 ∣ x) : 8 ∣ x^2-1 := by
    have t : x = 2*(x/2)+1 := by omega
    let y := x/2
    have k : 2 ∣ y*(y+1) := by
      by_cases a : (2:ℤ) ∣ y
      · exact dvd_mul_of_dvd_left a _
      exact dvd_mul_of_dvd_right (by omega) _
    obtain ⟨m,n⟩ := k
    refine ⟨m,?_⟩
    change x = 2*y+1 at t
    rw [t]
    linarith
  have d3 (x : ℤ) (q : ¬ 3 ∣ x) : 3 ∣ x^2-1 := by
    rw [show x^2-1 = (x-1)*(x+1) by ring]
    by_cases t : (3:ℤ) ∣ x-1
    · exact dvd_mul_of_dvd_left t _
    exact dvd_mul_of_dvd_right (by omega) _
  have g : 8 ∣ (a^2-1)*(b^2-1) := by
    by_cases q : (2:ℤ) ∣ a
    · exact dvd_mul_of_dvd_right (d2 b (two q)) _
    exact dvd_mul_of_dvd_left (d2 a q) _
  have k : 3 ∣ (a^2-1)*(b^2-1) := by
    by_cases q : (3:ℤ) ∣ a
    · exact dvd_mul_of_dvd_right (d3 b (three q)) _
    exact dvd_mul_of_dvd_left (d3 a q) _
  omega

theorem product_sign {a b : ℤ} (h : ∃ i j : ℤ, i*a+j*b = 1) :
    0 ≤ (a^2-1)*(b^2-1) := by
  obtain ⟨i,j,e⟩ := h
  by_cases q : a = 0
  · rw [q,mul_zero,zero_add] at e
    have t : b ∣ (1:ℤ) := ⟨j,by rw [mul_comm,e]⟩
    have := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr t)
    rcases (show b=1 ∨ b = -1 by omega) with rfl|rfl <;> simp
  by_cases t : b = 0
  · rw [t,mul_zero,add_zero] at e
    have v : a ∣ (1:ℤ) := ⟨i,by rw [mul_comm,e]⟩
    have := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr v)
    rcases (show a=1 ∨ a = -1 by omega) with rfl|rfl <;> simp
  have l := sq_pos_of_ne_zero q
  have r := sq_pos_of_ne_zero t
  exact mul_nonneg (by omega) (by omega)

theorem integral_index (x : Expr) (h : Primitive x.vec) :
    ∃ n : ℤ, 0 ≤ n ∧ Index x.col n := by
  induction x with
  | flat => exact ⟨0,le_rfl,by unfold Index;decide +kernel⟩
  | turn x ih =>
    obtain ⟨n,k,t⟩ := ih (Primitive.of_mark (m := M.turn) h)
    exact ⟨n,k,by unfold Index;rw [Expr.col,S,f_rotate];exact t⟩
  | down x ih =>
    have e : (M.twist 1).act x.vec = x.vec.shift 1 := by
      apply V.eq <;> simp [M.twist,M.act,V.shift,_root_.add_comm]
    obtain ⟨n,k,t⟩ := ih (Primitive.of_mark (m := M.twist 1) (by rw [e];exact h))
    exact ⟨n,k,by unfold Index;rw [Expr.col,f_D];exact t⟩
  | back x ih =>
    have e : (M.twist (-1)).act x.vec = x.vec.shift (-1) := by
      apply V.eq <;> simp [M.twist,M.act,V.shift,_root_.add_comm]
    obtain ⟨n,k,t⟩ := ih (Primitive.of_mark (m := M.twist (-1)) (by rw [e];exact h))
    exact ⟨n,k,by unfold Index;rw [Expr.col,f_B];exact t⟩
  | sum x y ih jh =>
    have a : Primitive (x.vec.sum y.vec) := h
    obtain ⟨u,v,b⟩ := a.parts
    obtain ⟨m,r,t⟩ := ih u
    obtain ⟨n,s,w⟩ := jh v
    obtain ⟨j,e⟩ := product_dvd b
    have l := product_sign b
    have i : 0 ≤ j := by omega
    refine ⟨x.vec.q^2*n + y.vec.q^2*m + j,by positivity,?_⟩
    unfold Index at t w ⊢
    rw [Expr.col,f_join,x.atVec.1,y.atVec.1]
    have k := congrArg (fun z : ℤ => (z:Rat)) e
    push_cast at k ⊢
    rw [show f x.col = 24*(m:Rat)-1 from eq_sub_of_add_eq t,
      show f y.col = 24*(n:Rat)-1 from eq_sub_of_add_eq w]
    linarith

def response (e : Diagram) :=
  derivative (e.polynomial (box true)) - derivative (e.polynomial (box false))

theorem response_index {d e : Diagram} (u : Splice.Chart d.raw.col e.raw.col)
    (h : e.raw.vec = eta) : response e = f d.raw.col + 1 := by
  rw [u.preserves,response,derivative_difference h]

end Jones.Arborescent.Pillow.Geometry.EvenFillings
