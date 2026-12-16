import ArborescentTopology.SignedFactors

/-!
# Both canonical signs have connected ten-crossing presentations of curvature 48
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Extremal

open Ball SumBall Screen Three
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

open Raw.Examples Raw.Laurent

def two (b : Bool) := Expr.turn (twists b 2 .flat)
def three (b : Bool) := turn3 (twists (!b) 3 .flat)
def five (b : Bool) := turn3 (twists (!b) 5 .flat)
def pair23 (b : Bool) := Expr.sum (two b) (three b)
def handSign (b : Bool) : ℤ := if b then -1 else 1

theorem pair_placed (b : Bool) : Placed join (pair23 b)
    (join (slope ⟨2,-handSign b⟩) (slope ⟨3,handSign b⟩)) := by
  apply putTogether
  · apply (Placed.rational_iff (by cases b <;> trivial)).mpr
    apply slope_sign
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · apply (Placed.rational_iff (by cases b <;> trivial)).mpr
    apply slope_sign
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem five_placed (b : Bool) : Placed join (five b) (slope ⟨5,handSign b⟩) := by
  apply (Placed.rational_iff (by cases b <;> trivial)).mpr
  apply slope_sign
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem data (b : Bool) :
    (Diagram.draw (pair23 b)).SingleCycle (Diagram.draw (five b)) ∧
    Raw.Det (pair23 b).col (five b).col ∧ Raw.K (pair23 b).col (five b).col = 48 ∧
    (pair23 b).cost + (five b).cost = 10 := by
  cases b
  · exact ⟨by unfold Diagram.SingleCycle Diagram.Wiring.single; decide +kernel,low⟩
  · unfold Diagram.SingleCycle Diagram.Wiring.single Raw.Det
    decide +kernel

theorem coefficients {b : Bool} {v : Poly} {w : ℤ}
    (h : Represents (pair23 b) (five b) w v) :
    V.UnitVal (value v) ∧ curvature v = 48 := by
  obtain ⟨_,d,t,_⟩ := data b
  obtain ⟨e,g⟩ := h.invariants
  refine ⟨?_,Rat.intCast_inj.mp (g.symm.trans (t.trans (by decide +kernel)))⟩
  have p : (value v:Rat) = 1 ∨ (value v:Rat) = -1 := by
    rcases d with d|d <;> rcases e with e|e <;> rw [d] at e
    · exact .inl e.symm
    · exact .inr (neg_eq_iff_eq_neg.mp e.symm)
    · exact .inr e.symm
    · exact .inl (neg_inj.mp e.symm)
  rcases p with p|p
  · exact .inl (Rat.intCast_inj.mp (p.trans (by decide +kernel)))
  · exact .inr (Rat.intCast_inj.mp (p.trans (by decide +kernel)))

theorem ten_tiles {K : Set RoundThree} (h : Factor K) :
    Diagram.IsCircle K ∧ HasProjection K 10 ∧
    ∃ P : Diagram.Presentation K, P.left.count + P.right.count = 10 ∧
      V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48 := by
  obtain ⟨e,u,f⟩ := h
  obtain ⟨b,rfl⟩ : ∃ b, e = handSign b := by
    rcases u with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨P,l,r,i,j⟩ := Diagram.draw_presentation (pair_placed b) (five_placed b)
  let Q : Diagram.Presentation K := ⟨P.left,P.right,f.trans P.realizes⟩
  have s := (Diagram.single_unmark P.left P.right).mp (by rw [l,r];exact (data b).1)
  have m : Q.left.count + Q.right.count = 10 := by
    change P.left.count + P.right.count = 10
    rw [i,j]
    exact (data b).2.2.2
  exact ⟨(Diagram.single_circle _ _ s).motion Q.realizes.symm,
    m ▸ presented_projection Q,Q,m,coefficients (Diagram.polynomial_draw l r s)⟩

end Jones.Arborescent.Pillow.Geometry.Extremal
