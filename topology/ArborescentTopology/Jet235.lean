import ArborescentTopology.TraceWinds

/-!
# Evaluation of the rational triple jet in all orders and signs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Jones.TL₂.SecondOrder (join)
open Assembly

variable {x y z : C}

theorem jet_ordered (r : Rational x) (s : Rational y) (t : Rational z)
    (a : x.a.c = 2) (b : y.a.c = 3) (c : z.a.c ^ 2 = 25) (d : Det (join x y) z) :
    Raw.K (join x y) z = 48 := by
  obtain ⟨n,k,h⟩ := Raw.family r s t a b d
  rw [c] at k
  have j : (6*(n:ℚ)+1)^2 = (5:ℚ)^2 := by rw [← k]; norm_num
  have i : n = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with q|q
    · have : 6*n+1 = 5 := by exact_mod_cast q
      omega
    have : 6*n+1 = -5 := by exact_mod_cast q
    omega
  rw [h,i]
  norm_num

theorem jet_second (r : Rational x) (s : Rational y) (t : Rational z)
    (a : x.a.c = 2) (b : y.a.c ^ 2 = 9) (c : z.a.c ^ 2 = 25) (d : Det (join x y) z) :
    Raw.K (join x y) z = 48 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show y.a.c^2 = (3:ℚ)^2 by rw [b];norm_num) with q|q
  · exact jet_ordered r s t a q c d
  have j := jet_ordered r s.negative t a
    (by change -y.a.c = 3;rw [q,neg_neg]) c d.turn.sign.turn.turn
  rw [Raw.add_comm,add_N,K_N,Raw.add_comm] at j
  exact j

theorem jet_signs (r : Rational x) (s : Rational y) (t : Rational z)
    (a : x.a.c ^ 2 = 4) (b : y.a.c ^ 2 = 9) (c : z.a.c ^ 2 = 25) (d : Det (join x y) z) :
    Raw.K (join x y) z = 48 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x.a.c^2 = (2:ℚ)^2 by rw [a];norm_num) with q|q
  · exact jet_second r s t q b c d
  have j := jet_second r.negative s t (by change -x.a.c = 2;rw [q,neg_neg]) b c d.sign
  rw [add_N,K_N] at j
  exact j

theorem jet_permuted (r : Rational x) (s : Rational y) (t : Rational z)
    (a : x.a.c ^ 2 = 4) (b : y.a.c ^ 2 = 9 ∧ z.a.c ^ 2 = 25 ∨
      y.a.c ^ 2 = 25 ∧ z.a.c ^ 2 = 9) (d : Det (join x y) z) :
    Raw.K (join x y) z = 48 := by
  rcases b with ⟨l,m⟩|⟨l,m⟩
  · exact jet_signs r s t a l m d
  rw [K_turn,K_turn,Raw.add_comm]
  exact jet_signs r t s a m l (by rw [Raw.add_comm];exact d.turn.turn)

theorem jet_denominator (w : Expr) :
    w.col.a.c ^ 2 = (((Raw.orient w.vec).q : ℚ))^2 := by
  rw [w.atVec.1,Raw.integral_sign]
  exact_mod_cast (show w.vec.q ^ 2 = (w.vec.q.natAbs : ℤ) ^ 2 by
    rw [Int.natCast_natAbs,sq_abs])

theorem jet_triple {u w b : Expr} {v : Jones.Arborescent.Tree.Vertex} {f : Frame v}
    (i : u.box) (j : w.box) (k : b.box)
    (e : f.a.x = Raw.orient b.vec) (g : f.b.x = Raw.orient u.vec)
    (l : f.c.x = Raw.orient w.vec) (a : Connector.Poincare v)
    (d : Det (Expr.sum u w).col b.col) : Raw.K (Expr.sum u w).col b.col = 48 := by
  have x := Expr.rational k
  have y := Expr.rational i
  have z := Expr.rational j
  have r : b.col.a.c ^ 2 = (v.a : ℚ)^2 := by rw [jet_denominator,f.denoms.1,e]
  have s : u.col.a.c ^ 2 = (v.b : ℚ)^2 := by rw [jet_denominator,f.denoms.2.1,g]
  have t : w.col.a.c ^ 2 = (v.c : ℚ)^2 := by rw [jet_denominator,f.denoms.2.2,l]
  have q : (v.a = 2 ∧ ((v.b = 3 ∧ v.c = 5) ∨ (v.b = 5 ∧ v.c = 3))) ∨
      (v.b = 2 ∧ ((v.c = 3 ∧ v.a = 5) ∨ (v.c = 5 ∧ v.a = 3))) ∨
      (v.c = 2 ∧ ((v.a = 3 ∧ v.b = 5) ∨ (v.a = 5 ∧ v.b = 3))) := by
    unfold Connector.Poincare at a
    omega
  change Det (join u.col w.col) b.col at d
  change Raw.K (join u.col w.col) b.col = 48
  rcases q with ⟨p,h⟩|⟨p,h⟩|⟨p,h⟩
  · rw [K_turn,K_turn]
    exact jet_permuted x y z (by norm_num [r,p])
      (by rcases h with ⟨m,n⟩|⟨m,n⟩ <;> norm_num [s,t,m,n]) d.turn.turn
  · exact jet_permuted y z x (by norm_num [s,p])
      (by rcases h with ⟨m,n⟩|⟨m,n⟩ <;> norm_num [t,r,m,n]) d
  rw [K_turn]
  exact jet_permuted z x y (by norm_num [t,p])
    (by rcases h with ⟨m,n⟩|⟨m,n⟩ <;> norm_num [r,s,m,n]) d.turn

end Jones.Arborescent.Pillow.Geometry.Direct
