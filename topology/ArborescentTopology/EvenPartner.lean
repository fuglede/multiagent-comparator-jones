import ArborescentTopology.JonesDerivative

/-!
# The cancelling and full-twist diagrams have a common framing offset
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

/-- Both fillings use two tiles. The first is fixed and only the
second crossing changes. Three turns choose the positive lift (n,1). -/
def word (i : Bool) : Expr := .turn (.turn (.turn (Moves.step i (.back .flat))))
def box (i : Bool) : Diagram := draw (word i)
def number (i : Bool) : ℕ := if i then 2 else 0
def column (i : Bool) : V := ⟨number i,1⟩

theorem partner_data (i : Bool) :
    (word i).box ∧ (word i).vec = column i ∧ (box i).raw.vec = column i ∧
    (box i).wires = .v ∧ (box i).count = 2 := by
  cases i <;> exact ⟨trivial,rfl,rfl,rfl,rfl⟩

theorem partner_col (i : Bool) : (box i).raw.col = TwoFillings.partner (number i) := by
  have t {p q : Col Rat} (a : p.a=q.a) (b : p.b=q.b) : p=q := by
    cases p;cases q;exact Col.mk.injEq .. |>.mpr ⟨a,b⟩
  cases i <;> apply t <;> apply eqJ <;> decide +kernel

theorem partner_phase (i : Bool) :
    (pair Jones.TL₂.SecondOrder.horizontal (TwoFillings.partner (number i))).l =
      ((3*writhe .horizontal (box i) - exponent (box i).raw : ℤ) : Rat)/4 := by
  cases i <;> decide +kernel

variable {d : Diagram}

theorem horizontal_wires (h : d.raw.vec = ⟨1,0⟩) : d.wires = .h := by
  have t := Periods.records_vec d
  rw [h] at t
  cases e : d.wires <;> rw [e] at t <;> revert t <;> decide

theorem one_cycle (h : d.raw.vec = ⟨1,0⟩) (i : Bool) : SingleCycle d (box i) := by
  rw [SingleCycle,horizontal_wires h,(partner_data i).2.2.2.1]
  unfold Wiring.single
  decide

def arrows := Wiring.h.arrows .v

theorem writhe_split (h : d.raw.vec = ⟨1,0⟩) (i : Bool) :
    writhe d (box i) = d.signedCount arrows + writhe .horizontal (box i) := by
  unfold writhe
  rw [horizontal_wires h,(partner_data i).2.2.2.1]
  simp only [signedCount,zero_add]
  rfl

def offset (d : Diagram) : Rat := ((exponent d.raw - 3*d.signedCount arrows : ℤ) : Rat)/4

theorem common_phase (h : d.raw.vec = ⟨1,0⟩) (i : Bool) :
    (pair Jones.TL₂.SecondOrder.horizontal (TwoFillings.partner (number i))).l -
      phaseSlope d.raw (box i).raw (writhe d (box i)) = offset d := by
  rw [partner_phase,writhe_split h,phaseSlope,offset]
  push_cast
  ring

theorem at_horizontal (h : d.raw.vec = ⟨1,0⟩) :
    d.raw.col.a.c = 1 ∧ d.raw.col.b.c = 0 := by
  have t := d.raw.atVec
  rw [h] at t
  exact t

theorem even_derivative (h : d.raw.vec = ⟨1,0⟩) (i : Bool) :
    V.UnitVal (value (d.polynomial (box i))) ∧
      derivative (d.polynomial (box i)) = offset d + TwoFillings.slope d.raw.col (number i) := by
  obtain ⟨a,b⟩ := at_horizontal h
  obtain ⟨c,e,_⟩ := TwoFillings.derivative d.raw.col a b
  have u : (pair d.raw.col (box i).raw.col).c = 1 := by
    rw [partner_col]
    cases i
    · exact c
    exact e
  obtain ⟨t,j⟩ := derivative_formula (oriented_represents _ _ (one_cycle h i)) u
  refine ⟨t,?_⟩
  rw [j,partner_col,TwoFillings.slope,← common_phase h i]
  ring

theorem derivative_difference (h : d.raw.vec = ⟨1,0⟩) :
    derivative (d.polynomial (box true)) - derivative (d.polynomial (box false)) =
      f d.raw.col + 1 := by
  obtain ⟨a,b⟩ := at_horizontal h
  rw [(even_derivative h true).2,(even_derivative h false).2,add_sub_add_left_eq_sub]
  exact (TwoFillings.derivative _ a b).2.2

end Jones.Arborescent.Pillow.Geometry.EvenFillings
