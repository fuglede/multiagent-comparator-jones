import Proofs.KhovanovHomologyScalarComparison

/-! The terminal mod-two basis lifts in its original bidegrees. -/

namespace Jones.Khovanov.Reduction

open Pivot IntegralRank
open Linearization (sum sum_cons sum_delta)

variable {input : FiniteComplex}

/-- Choose homogeneous representatives for the terminal mod-two basis
in the original complex. -/
theorem NormalForm.homogeneous_binary_basis (r : NormalForm input) :
    ∃ z : Fin r.terminal.nodes.length → Pivot.Vector input.Index,
      (∀ i, supportedIn input.degree (r.terminal.degree (r.terminal.nodes.get i)) (z i)) ∧
      IndependentBinaryCycles input.differential z := by
  classical
  let node (i : Fin r.terminal.nodes.length) := r.terminal.nodes.get i
  have nodeInjective : Function.Injective node := by
    intro i j eq
    apply Fin.ext
    exact r.terminal.nodup.eq_of_getElem_eq i.isLt j.isLt eq
  have representative (i : Fin r.terminal.nodes.length) :
      ∃ z : input.differential.Cycle,
        (Quotient.mk _ z : input.differential.Homology) = r.classOfCoordinates (basis (node i)) ∧
        supportedIn input.degree (r.terminal.degree (node i)) z.val := by
    apply (r.homologyCoordinates_degree).mp
    rw [r.homologyCoordinates_classOfCoordinates]
    intro t different
    have ne : node i ≠ t := fun equal => different (equal ▸ rfl)
    simp [basis, ne]
  let z (i : Fin r.terminal.nodes.length) := (representative i).choose
  have coordinate (i : Fin r.terminal.nodes.length) :
      r.homologyCoordinates (Quotient.mk _ (z i)) = basis (node i) := by
    rw [(representative i).choose_spec.1, r.homologyCoordinates_classOfCoordinates]
  refine ⟨fun i => (z i).val, fun i => (representative i).choose_spec.2, fun i => (z i).property, ?_⟩
  intro coeff preimage boundary
  have sums (indices : List (Fin r.terminal.nodes.length)) :
      ∃ u : input.differential.Cycle,
        u.val = (fun t => sum indices (fun i => coeff i && (z i).val t)) ∧
        r.homologyCoordinates (Quotient.mk _ u) = fun t => sum indices (fun i => coeff i && basis (node i) t) := by
    induction indices with
    | nil => exact ⟨⟨zero, input.differential.map_zero⟩, rfl, r.zeroClass_coordinates⟩
    | cons i rest ih =>
      obtain ⟨u, value, coords⟩ := ih
      cases used : coeff i with
      | false => exact ⟨u, by simpa [sum_cons, used] using value, by simpa [sum_cons, used] using coords⟩
      | true =>
        let w := input.differential.addCycles (z i) u
        have wValue : w.val = (fun t => sum (i :: rest) (fun j => coeff j && (z j).val t)) := by
          change add (z i).val u.val = _
          rw [value]
          simp only [sum_cons, used, Bool.true_and]
          rfl
        refine ⟨w, wValue, ?_⟩
        change r.homologyCoordinates (input.differential.addClasses (Quotient.mk _ (z i)) (Quotient.mk _ u)) = _
        calc
          _ = add (r.homologyCoordinates (Quotient.mk _ (z i))) (r.homologyCoordinates (Quotient.mk _ u)) :=
            r.homologyCoordinates_add (Quotient.mk _ (z i)) (Quotient.mk _ u)
          _ = _ := by
            rw [coordinate, coords]
            simp only [sum_cons, used, Bool.true_and]
            rfl
  obtain ⟨u, value, coords⟩ := sums (List.finRange r.terminal.nodes.length)
  have trivial : (Quotient.mk _ u : input.differential.Homology) = input.differential.zeroClass := by
    apply Quotient.sound
    exact ⟨preimage, by change input.differential.d preimage = add u.val zero; rw [add_zero, value]; exact boundary⟩
  rw [trivial, r.zeroClass_coordinates] at coords
  funext j
  have atNode := congrFun coords (node j)
  change false = sum (List.finRange r.terminal.nodes.length) (fun i => coeff i && basis (node i) (node j)) at atNode
  have compare (i : Fin r.terminal.nodes.length) : basis (node i) (node j) = (j == i) := by
    by_cases equal : i = j
    · subst i
      simp [basis]
    · have ne : node i ≠ node j := fun h => equal (nodeInjective h)
      simp [basis, ne, Ne.symm equal]
  simp only [compare, Bool.and_comm (coeff _) (_ == _), sum_delta (List.finRange r.terminal.nodes.length)
    (List.nodup_finRange _) j (List.mem_finRange j)] at atNode
  exact atNode.symm

end Jones.Khovanov.Reduction

namespace Jones.Khovanov.RationalFiltration

open IntegralRank (rationalCombination)

variable {α β : Type}

/-- Keep the coordinates in the given bidegree. -/
def degreePart [OfNat β 0] (grade : α → Int × Int) (q : Int × Int) (v : α → β) : α → β :=
  fun t => if grade t = q then v t else 0

def degreeProjection (grade : α → Int × Int) (q : Int × Int) : Linear α where
  map := degreePart grade q
  map_add u v := by
    funext t
    by_cases same : grade t = q <;> simp [degreePart, same, add, Rat.zero_add]
  map_scale a v := by
    funext t
    by_cases same : grade t = q <;> simp [degreePart, same, scale, Rat.mul_zero]

/-- A homogeneous span relation uses coefficients in the indicated
bidegree and a boundary preimage in the preceding homological degree. -/
theorem homogeneous_span_relation (grade : α → Int × Int) (d : Linear α)
    (commute : ∀ q v, d (degreePart grade q v) = degreePart grade (q.1 + 1, q.2) (d v))
    {r : Nat} {degree : Int × Int} {degrees : Fin r → Int × Int}
    {cycles : Fin r → α → Rat} {v : α → Rat}
    (homogeneous : ∀ i t, grade t ≠ degrees i → cycles i t = 0)
    (support : ∀ t, grade t ≠ degree → v t = 0)
    {c : Fin r → Rat} {w : α → Rat}
    (relation : d w = sub v (rationalCombination cycles c)) :
    ∃ c' w', (∀ i, degrees i ≠ degree → c' i = 0) ∧
      (∀ t, grade t ≠ (degree.1 - 1, degree.2) → w' t = 0) ∧
      d w' = sub v (rationalCombination cycles c') := by
  let c' (i : Fin r) := if degrees i = degree then c i else 0
  let projection := degreeProjection grade degree
  have keep : projection v = v := by
    funext t
    by_cases same : grade t = degree <;> simp [projection, degreeProjection, degreePart, same, support]
  have combination : projection (rationalCombination cycles c) = rationalCombination cycles c' := by
    rw [projection.rationalCombination]
    funext t
    unfold rationalCombination
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change c i * degreePart grade degree (cycles i) t = c' i * cycles i t
    by_cases stays : degrees i = degree
    · by_cases atT : grade t = degree
      · simp [c', stays, degreePart, atT]
      · simp [c', stays, degreePart, atT, homogeneous i t (by rwa [stays]), Rat.mul_zero]
    · by_cases atT : grade t = degree
      · simp [c', stays, degreePart, atT, homogeneous i t (by rwa [atT, ne_comm]), Rat.mul_zero]
      · simp [c', stays, degreePart, atT, Rat.mul_zero, Rat.zero_mul]
  refine ⟨c', degreePart grade (degree.1 - 1, degree.2) w, fun i away => ite_eq_right away,
    fun t away => ite_eq_right away, ?_⟩
  have shift : (degree.1 - 1 + 1, degree.2) = degree := Prod.ext (by omega) rfl
  rw [commute, shift, relation]
  change projection (sub v (rationalCombination cycles c)) = _
  rw [projection.map_sub, keep, combination]

end Jones.Khovanov.RationalFiltration

namespace Jones.Khovanov.ReducedScalars

open ConcreteCube

variable {n : Nat} {word : BraidWord n}

open RationalFiltration (degreePart degreeProjection)

local notation "bidegreePart" => degreePart State.bidegree
local notation "bidegreeProjection" => degreeProjection State.bidegree

private theorem signedCoefficient_marked_zero (s t : State word)
    (wrongDegree : t.bidegree ≠ (s.bidegree.1 + 1, s.bidegree.2)) :
    UnreducedCube.signedCoefficient (s, true) (t, true) = 0 := by
  apply UnreducedCube.signedCoefficient_zero_of_no_edge
  intro i member
  obtain ⟨u, listed, same⟩ := List.mem_map.mp ((UnreducedCube.marked_edge i s).mem_iff.mp member)
  have : u = t := congrArg Prod.fst same
  subst u
  exact wrongDegree (edge_bidegree i listed)

private theorem signedDifferential_bidegreePart (degree : Int × Int) (v : State word → Int) :
    signedDifferential (bidegreePart degree v) = bidegreePart (degree.1 + 1, degree.2) (signedDifferential v) := by
  funext t
  unfold signedDifferential UnreducedCube.signedDifferential degreePart
  by_cases same : t.bidegree = (degree.1 + 1, degree.2)
  · rw [ite_eq_left same]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨s, label⟩ _
    cases label with
    | false => rfl
    | true =>
      by_cases source : s.bidegree = degree
      · simp [includeVector, source]
      · have wrong : t.bidegree ≠ (s.bidegree.1 + 1, s.bidegree.2) := by
          intro edge
          apply source
          have grades := edge.symm.trans same
          have first := congrArg (fun p : Int × Int => p.1) grades
          change s.bidegree.1 + 1 = degree.1 + 1 at first
          have second := congrArg (fun p : Int × Int => p.2) grades
          exact Prod.ext (by omega) second
        rw [signedCoefficient_marked_zero s t wrong]
        simp
  · rw [ite_eq_right same]
    have summand (s : UnreducedCube.State word) :
        includeVector (fun t => if t.bidegree = degree then v t else 0) s *
          UnreducedCube.signedCoefficient s (t, true) = 0 := by
      obtain ⟨s, label⟩ := s
      cases label with
      | false => simp [includeVector]
      | true =>
        by_cases source : s.bidegree = degree
        · have wrong : t.bidegree ≠ (s.bidegree.1 + 1, s.bidegree.2) := fun eq => same (by simpa [source] using eq)
          rw [signedCoefficient_marked_zero s t wrong, Int.mul_zero]
        · simp [includeVector, source]
    simp [summand, UnreducedCube.sum_const_zero]

/-- Every homogeneous binary cocycle lifts to an integral cocycle in
the same bidegree. -/
theorem homogeneous_integral_cycle_lift (saturated : IntegralRank.SaturatedAtTwo (signedDifferential (word := word)))
    (degree : Int × Int) (v : Pivot.Vector (State word))
    (closed : (LinearizedCube.complex word).d v = Pivot.zero) (support : Pivot.supportedIn State.bidegree degree v) :
    ∃ z, signedDifferential z = (fun _ => 0) ∧ modTwo z = v ∧ ∀ t, t.bidegree ≠ degree → z t = 0 := by
  obtain ⟨w, wClosed, reduced⟩ := integral_cycle_lift_of_saturated saturated v closed
  refine ⟨bidegreePart degree w, ?_, ?_, fun t different => ite_eq_right different⟩
  · rw [signedDifferential_bidegreePart, wClosed]
    funext t
    simp [degreePart]
  · funext t
    by_cases same : t.bidegree = degree
    · simpa only [modTwo, degreePart, ite_eq_left same] using congrFun reduced t
    · rw [support t same]
      change UnreducedCube.parity (if t.bidegree = degree then w t else 0) = false
      rw [ite_eq_right same]
      decide

open RationalFiltration (Linear add scale sub)

private theorem rationalize_bidegreePart (degree : Int × Int) (z : State word → Int) :
    (fun t => ((bidegreePart degree z t : Int) : Rat)) = bidegreePart degree (fun t => (z t : Rat)) := by
  funext t
  by_cases same : t.bidegree = degree <;> simp [degreePart, same]

private theorem rationalDifferential_bidegreeProjection (degree : Int × Int) (v : State word → Rat) :
    rationalDifferential (bidegreeProjection degree v) =
      bidegreeProjection (degree.1 + 1, degree.2) (rationalDifferential v) := by
  obtain ⟨a, nonzero, z, lifted⟩ :=
    IntegralRank.clear_denominators (ConcreteCube.states word) ConcreteCube.mem_states v
  change (fun t => (z t : Rat)) = scale a v at lifted
  have projected := congrArg (fun w : State word → Int => fun t => (w t : Rat))
    (signedDifferential_bidegreePart degree z)
  change (fun t => (signedDifferential (bidegreePart degree z) t : Rat)) =
    fun t => ((bidegreePart (degree.1 + 1, degree.2) (signedDifferential z) t : Int) : Rat) at projected
  rw [rationalize_signedDifferential, rationalize_bidegreePart, rationalize_bidegreePart,
    rationalize_signedDifferential, lifted] at projected
  change (rationalLinear word) (bidegreeProjection degree (scale a v)) =
    bidegreeProjection (degree.1 + 1, degree.2) ((rationalLinear word) (scale a v)) at projected
  rw [(bidegreeProjection degree).map_scale, (rationalLinear word).map_scale,
    (rationalLinear word).map_scale, (bidegreeProjection (degree.1 + 1, degree.2)).map_scale] at projected
  funext t
  have atT := congrFun projected t
  change a * rationalDifferential (bidegreeProjection degree v) t =
    a * bidegreeProjection (degree.1 + 1, degree.2) (rationalDifferential v) t at atT
  have cancel := congrArg (fun x => a⁻¹ * x) atT
  simpa only [← Rat.mul_assoc, Rat.inv_mul_cancel a nonzero, Rat.one_mul] using cancel

/-- The signed rational ordinary differential has bidegree (1,0). -/
theorem rationalDifferential_supported {degree : Int × Int} {v : State word → Rat}
    (support : ∀ s, s.bidegree ≠ degree → v s = 0)
    (t : State word) (away : t.bidegree ≠ (degree.1 + 1, degree.2)) : rationalDifferential v t = 0 := by
  have kept : bidegreeProjection degree v = v := by
    funext s
    by_cases same : s.bidegree = degree
    · exact ite_eq_left same
    · exact (ite_eq_right same).trans (support s same).symm
  have h := rationalDifferential_bidegreeProjection degree v
  rw [kept] at h
  exact (congrFun h t).trans (ite_eq_right away)

/-- Project a rational span relation to a single bidegree, including the
boundary preimage in the preceding homological degree. -/
theorem homogeneous_span_relation {r : Nat} {degree : Int × Int} {degrees : Fin r → Int × Int}
    {cycles : Fin r → State word → Rat} {v : State word → Rat}
    (homogeneous : ∀ i t, t.bidegree ≠ degrees i → cycles i t = 0)
    (support : ∀ t, t.bidegree ≠ degree → v t = 0)
    {c : Fin r → Rat} {w : State word → Rat}
    (relation : rationalDifferential w = sub v (IntegralRank.rationalCombination cycles c)) :
    ∃ c' w', (∀ i, degrees i ≠ degree → c' i = 0) ∧
      rationalDifferential w' = sub v (IntegralRank.rationalCombination cycles c') := by
  obtain ⟨c', w', coeff, _, eq⟩ := RationalFiltration.homogeneous_span_relation State.bidegree
    (rationalLinear word) rationalDifferential_bidegreeProjection homogeneous support relation
  exact ⟨c', w', coeff, eq⟩

end Jones.Khovanov.ReducedScalars

namespace Jones.Khovanov.Reduction

open IntegralRank ReducedScalars

/-- Saturation at two lets the terminal mod-two basis lift to independent
integral and rational classes in the same bidegrees, with multiplicity. -/
theorem homogeneous_scalar_lifts (b : Braid)
    (saturated : SaturatedAtTwo (ReducedScalars.signedDifferential (word := b.word))) :
    let r := braidNormalForm b
    ∃ z : Fin r.terminal.nodes.length → ConcreteCube.State b.word → Int,
      (∀ i t, t.bidegree ≠ r.terminal.degree (r.terminal.nodes.get i) → z i t = 0) ∧
      IndependentBinaryCycles (LinearizedCube.complex b.word) (fun i => ReducedScalars.modTwo (z i)) ∧
      IndependentCycleRepresentatives ReducedScalars.signedDifferential z ∧
      ReducedScalars.IndependentRationalCycles b.word (fun i t => (z i t : Rat)) := by
  classical
  let r := braidNormalForm b
  obtain ⟨family, support, classes⟩ := r.homogeneous_binary_basis
  have lift (i : Fin r.terminal.nodes.length) :=
    homogeneous_integral_cycle_lift saturated _ (family i) (classes.1 i) (support i)
  let z (i : Fin r.terminal.nodes.length) := (lift i).choose
  have reduction (i : Fin r.terminal.nodes.length) : ReducedScalars.modTwo (z i) = family i := (lift i).choose_spec.2.1
  have closed (i : Fin r.terminal.nodes.length) : ReducedScalars.signedDifferential (z i) = fun _ => 0 :=
    (lift i).choose_spec.1
  have binary : IndependentBinaryCycles (LinearizedCube.complex b.word) (fun i => ReducedScalars.modTwo (z i)) := by
    rwa [show (fun i => ReducedScalars.modTwo (z i)) = family from funext reduction]
  have integral := saturated.independentCycles_of_modTwo (LinearizedCube.complex b.word)
    modTwo_signedDifferential z closed binary
  exact ⟨z, fun i => (lift i).choose_spec.2.2, binary, integral,
    integral.rationalize (ConcreteCube.states b.word) ConcreteCube.mem_states
      (ReducedScalars.rationalLinear b.word) rationalize_signedDifferential⟩

open RationalFiltration (sub)

/-- The reduced rational homology has a basis indexed by the computed
mod-two table, with each basis vector in its indicated bidegree. -/
def HasRationalBasisInComputedDegrees (b : Braid) : Prop :=
  let terminal := (braidNormalForm b).terminal
  let degree (i : Fin terminal.nodes.length) := terminal.degree (terminal.nodes.get i)
  ∃ cycles : Fin terminal.nodes.length → ConcreteCube.State b.word → Rat,
    ReducedScalars.IndependentRationalCycles b.word cycles ∧
    (∀ i t, t.bidegree ≠ degree i → cycles i t = 0) ∧
    ∀ q v, ReducedScalars.rationalDifferential v = (fun _ => 0) →
      (∀ t, t.bidegree ≠ q → v t = 0) →
      ∃ c w, (∀ i, degree i ≠ q → c i = 0) ∧
        ReducedScalars.rationalDifferential w = sub v (rationalCombination cycles c)

theorem hasRationalBasisInComputedDegrees_of_saturated (b : Braid)
    (saturated : SaturatedAtTwo (ReducedScalars.signedDifferential (word := b.word))) :
    HasRationalBasisInComputedDegrees b := by
  obtain ⟨z, support, _, _, independent⟩ := homogeneous_scalar_lifts b saturated
  let r := braidNormalForm b
  let cycles (i : Fin r.terminal.nodes.length) (t : ConcreteCube.State b.word) : Rat := z i t
  have homogeneous (i : Fin r.terminal.nodes.length) (t : ConcreteCube.State b.word)
      (different : t.bidegree ≠ r.terminal.degree (r.terminal.nodes.get i)) : cycles i t = 0 := by
    simp [cycles, support i t different]
  refine ⟨cycles, independent, homogeneous, ?_⟩
  intro q v closed supported
  have count : (homologyDegrees b).length = r.terminal.nodes.length := by
    simp [homologyDegrees, r, FiniteComplex.degreeTable]
  have capacity (extended : Fin (r.terminal.nodes.length+1) → ConcreteCube.State b.word → Rat)
      (classes : ReducedScalars.IndependentRationalCycles b.word extended) : False := by
    have bound := ReducedScalars.rational_rank_le_modTwo b extended classes
    omega
  obtain ⟨c, w, relation⟩ :=
    IndependentRationalCycles.spans_of_rank_bound (d := ReducedScalars.rationalLinear b.word)
      independent capacity v closed
  exact homogeneous_span_relation homogeneous supported relation

/-- Equality of total ranks forces agreement of every reduced bidegree. -/
theorem hasRationalBasisInComputedDegrees_of_rational_rank (b : Braid) {r : Nat}
    (cycles : Fin r → ConcreteCube.State b.word → Rat)
    (classes : ReducedScalars.IndependentRationalCycles b.word cycles)
    (large : (homologyDegrees b).length ≤ r) : HasRationalBasisInComputedDegrees b :=
  hasRationalBasisInComputedDegrees_of_saturated b (reduced_saturated_at_two_of_rational_rank b cycles classes large)

end Jones.Khovanov.Reduction
