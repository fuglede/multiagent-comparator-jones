import Proofs.KhovanovStabilizationSectors
import Proofs.BarNatanFilteredStabilization
import Proofs.KhovanovAssociatedGraded

/-! Filtered chain maps and inverse homotopies for both signs of stabilization. -/

namespace Jones.Khovanov.StabilizationColors

open ConcreteCube BarNatan Pivot ComponentGraph ResolutionComponents
open BarNatanBasisChange (changeCube changeCube_add changeCube_involutive)
open BarNatanConjugation (fiber mem_fiber changeCube_eq_transform transform
  monomialComplex quantumFiltered multiplyAt multiplyAt_filtration intertwines_differential)

variable {n : Nat} (w : BraidWord n)

private def insert : (sign : Sign) → Vector (State w) → Vector (State (rightWord w sign))
  | .positive => extendVector w .positive
  | .negative => extendVertical w .negative

private def delete : (sign : Sign) → Vector (State (rightWord w sign)) → Vector (State w)
  | .positive => traceVertical w .positive
  | .negative => restrictVector w .negative

private def contract : (sign : Sign) →
    Vector (State (rightWord w sign)) → Vector (State (rightWord w sign))
  | .positive => positiveHomotopy w
  | .negative => negativeHomotopy w

private def changeCoordinates {a : BraidWord n} {m : Nat} {b : BraidWord m}
    (f : Vector (State a) → Vector (State b)) (v : Vector (State a)) : Vector (State b) :=
  changeCube (f (changeCube v))

def insertMonomial (sign : Sign) := changeCoordinates (insert w sign)
def deleteMonomial (sign : Sign) := changeCoordinates (delete w sign)
def contractMonomial (sign : Sign) := changeCoordinates (contract w sign)

theorem insertMonomial_positive : insertMonomial w .positive = extendMonomial w := rfl

private theorem changeCoordinates_add {a : BraidWord n} {m : Nat} {b : BraidWord m}
    (f : Vector (State a) → Vector (State b)) (linear : ∀ u v, f (add u v) = add (f u) (f v))
    (u v : Vector (State a)) :
    changeCoordinates f (add u v) = add (changeCoordinates f u) (changeCoordinates f v) := by
  simp only [changeCoordinates, changeCube_add, linear]

private theorem insert_add (sign : Sign) (u v : Vector (State w)) :
    insert w sign (add u v) = add (insert w sign u) (insert w sign v) := by
  funext t
  cases sign <;> simp [insert, extendVector, extendVertical, add, Bool.and_xor_distrib_left]

private theorem delete_add (sign : Sign) (u v : Vector (State (rightWord w sign))) :
    delete w sign (add u v) = add (delete w sign u) (delete w sign v) := by
  funext s
  cases sign <;> simp [delete, traceVertical, restrictVector, add, Bool.xor_left_comm, Bool.xor_comm]

private theorem contract_add (sign : Sign) (u v : Vector (State (rightWord w sign))) :
    contract w sign (add u v) = add (contract w sign u) (contract w sign v) := by
  funext s
  cases sign <;> simp [contract, positiveHomotopy, negativeHomotopy, traceVertical, add,
    Bool.and_xor_distrib_left, Bool.xor_left_comm]

theorem insertMonomial_add (sign : Sign) (u v : Vector (State w)) :
    insertMonomial w sign (add u v) = add (insertMonomial w sign u) (insertMonomial w sign v) :=
  changeCoordinates_add _ (insert_add w sign) u v
theorem deleteMonomial_add (sign : Sign) (u v : Vector (State (rightWord w sign))) :
    deleteMonomial w sign (add u v) = add (deleteMonomial w sign u) (deleteMonomial w sign v) :=
  changeCoordinates_add _ (delete_add w sign) u v
theorem contractMonomial_add (sign : Sign) (u v : Vector (State (rightWord w sign))) :
    contractMonomial w sign (add u v) = add (contractMonomial w sign u) (contractMonomial w sign v) :=
  changeCoordinates_add _ (contract_add w sign) u v

private theorem zero_of_add {α β : Type} (f : Vector α → Vector β)
    (linear : ∀ u v, f (add u v) = add (f u) (f v)) : f zero = zero := by
  simpa only [add_self] using linear zero zero

theorem insertMonomial_zero (sign : Sign) : insertMonomial w sign zero = zero :=
  zero_of_add _ (insertMonomial_add w sign)
theorem deleteMonomial_zero (sign : Sign) : deleteMonomial w sign zero = zero :=
  zero_of_add _ (deleteMonomial_add w sign)
theorem contractMonomial_zero (sign : Sign) : contractMonomial w sign zero = zero :=
  zero_of_add _ (contractMonomial_add w sign)

private theorem changeCube_monomial_d {a : BraidWord n} (v : Vector (State a)) :
    changeCube ((monomialComplex a).d v) = differential (changeCube v) :=
  intertwines_differential v

private theorem monomial_d_changeCube {a : BraidWord n} (u : Vector (State a)) :
    (monomialComplex a).d (changeCube u) = changeCube (differential u) := by
  have pair := congrArg changeCube (changeCube_monomial_d (changeCube u))
  simpa only [changeCube_involutive] using pair

theorem insertMonomial_chain (sign : Sign) (v : Vector (State w)) :
    insertMonomial w sign ((monomialComplex w).d v) =
      (monomialComplex (rightWord w sign)).d (insertMonomial w sign v) := by
  have chain u : insert w sign (differential u) = differential (insert w sign u) := by
    cases sign
    · exact (extendVector_chain w .positive u).symm
    · exact (extendVertical_negative_chain w u).symm
  simp only [insertMonomial, changeCoordinates, changeCube_monomial_d, monomial_d_changeCube, chain]

theorem deleteMonomial_chain (sign : Sign) (v : Vector (State (rightWord w sign))) :
    deleteMonomial w sign ((monomialComplex (rightWord w sign)).d v) =
      (monomialComplex w).d (deleteMonomial w sign v) := by
  have chain u : delete w sign (differential u) = differential (delete w sign u) := by
    cases sign
    · exact traceVertical_positive_chain w u
    · exact restrictVector_chain w .negative u
  simp only [deleteMonomial, changeCoordinates, changeCube_monomial_d, monomial_d_changeCube, chain]

theorem delete_insertMonomial (sign : Sign) (v : Vector (State w)) :
    deleteMonomial w sign (insertMonomial w sign v) = v := by
  simp only [deleteMonomial, insertMonomial, changeCoordinates, changeCube_involutive]
  cases sign
  · rw [delete, insert, traceVertical_extendVector, changeCube_involutive]
  · rw [delete, insert, restrictVector_extendVertical, changeCube_involutive]

theorem stabilization_homotopy (sign : Sign) (v : Vector (State (rightWord w sign))) :
    add ((monomialComplex (rightWord w sign)).d (contractMonomial w sign v))
      (contractMonomial w sign ((monomialComplex (rightWord w sign)).d v)) =
    add (insertMonomial w sign (deleteMonomial w sign v)) v := by
  have identity u :
      add (differential (contract w sign u)) (contract w sign (differential u)) =
        add (insert w sign (delete w sign u)) u := by
    cases sign
    · exact positiveHomotopy_identity w u
    · exact negativeHomotopy_identity w u
  simp only [insertMonomial, deleteMonomial, contractMonomial, changeCoordinates, changeCube_involutive,
    changeCube_monomial_d, monomial_d_changeCube]
  rw [← changeCube_add, identity, changeCube_add, changeCube_involutive]

private abbrev verticalCoefficient (sign : Sign) (b : Bool) (v : Vector (State (rightWord w sign))) :
    Vector (State w) := fun s => v (vertical w sign s b)

private abbrev capCupCoefficient (sign : Sign) (v : Vector (State (rightWord w sign))) :
    Vector (State w) := fun s => v (capCup w sign s)

private theorem changeCube_trace (sign : Sign) (v : Vector (State (rightWord w sign))) :
    traceVertical w sign (changeCube v) = changeCube (verticalCoefficient w sign true v) := by
  funext s
  simp only [traceVertical, changeCube_vertical, Bool.false_and, Bool.xor_false, Bool.true_and]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem deleteMonomial_positive (v : Vector (State (rightWord w .positive))) :
    deleteMonomial w .positive v = verticalCoefficient w .positive true v := by
  rw [deleteMonomial, changeCoordinates, delete, changeCube_trace, changeCube_involutive]

theorem insertMonomial_negative_vertical (v : Vector (State w)) (s : State w) (b : Bool) :
    insertMonomial w .negative v (vertical w .negative s b) = (!b && v s) := by
  simp only [insertMonomial, changeCoordinates, insert, changeCube_vertical, extendVertical_vertical,
    changeCube_involutive]
  cases b <;> simp

theorem insertMonomial_negative_capCup (v : Vector (State w)) (s : State w) :
    insertMonomial w .negative v (capCup w .negative s) = false := by
  have off : changeCube (fun _ : State w => false) s = false := congrFun (zero_of_add _ changeCube_add) s
  simpa only [insertMonomial, changeCoordinates, insert, changeCube_capCup, extendVertical_capCup] using off

theorem deleteMonomial_negative (v : Vector (State (rightWord w .negative))) :
    deleteMonomial w .negative v =
      add (verticalCoefficient w .negative false v)
        (add (verticalCoefficient w .negative true v) (multiplyAt (0,n) (verticalCoefficient w .negative true v))) := by
  have eval : restrictVector w .negative (changeCube v) =
      add (changeCube (verticalCoefficient w .negative false v))
        (add (changeCube (verticalCoefficient w .negative true v))
          (fun s => s.color (0,n) && changeCube (verticalCoefficient w .negative true v) s)) := by
    funext s
    change changeCube v (vertical w .negative s (!s.color (0,n))) = _
    rw [changeCube_vertical]
    cases color : s.color (0,n) <;> simp [add, color]
  rw [deleteMonomial, changeCoordinates, delete, eval, changeCube_add, changeCube_add, changeCube_involutive,
    changeCube_involutive, multiplyAt]

theorem contractMonomial_positive_vertical (v : Vector (State (rightWord w .positive))) (s : State w) (b : Bool) :
    contractMonomial w .positive v (vertical w .positive s b) = (!b && v (capCup w .positive s)) := by
  have read : (fun t => changeCube v (capCup w .positive t)) = changeCube (capCupCoefficient w .positive v) :=
    funext (changeCube_capCup w .positive v)
  simp only [contractMonomial, changeCoordinates, contract, changeCube_vertical, positiveHomotopy_vertical,
    read, changeCube_involutive]
  cases b <;> simp

theorem contractMonomial_positive_capCup (v : Vector (State (rightWord w .positive))) (s : State w) :
    contractMonomial w .positive v (capCup w .positive s) = false := by
  have off : changeCube (fun _ : State w => false) s = false := congrFun (zero_of_add _ changeCube_add) s
  simpa only [contractMonomial, changeCoordinates, contract, changeCube_capCup, positiveHomotopy_capCup]
    using off

theorem contractMonomial_negative_vertical (v : Vector (State (rightWord w .negative))) (s : State w) (b : Bool) :
    contractMonomial w .negative v (vertical w .negative s b) = false := by
  have off : changeCube (zero : Vector (State w)) = zero := zero_of_add _ changeCube_add
  simp only [contractMonomial, changeCoordinates, contract, changeCube_vertical, negativeHomotopy_vertical,
    show (fun _ : State w => false) = zero from rfl, off, zero, Bool.and_false, Bool.xor_false]

theorem contractMonomial_negative_capCup (v : Vector (State (rightWord w .negative))) (s : State w) :
    contractMonomial w .negative v (capCup w .negative s) = v (vertical w .negative s true) := by
  simp only [contractMonomial, changeCoordinates, contract, changeCube_capCup, negativeHomotopy_capCup]
  change changeCube (traceVertical w .negative (changeCube v)) s = _
  rw [changeCube_trace, changeCube_involutive]

theorem insertMonomial_filtered (sign : Sign) {q : Int} {v : Vector (State w)} (support : quantumFiltered q v) :
    quantumFiltered q (insertMonomial w sign v) := by
  cases sign
  · exact extendMonomial_filtered w support
  · intro t below
    rcases state_cases w .negative t with ⟨s,b,rfl⟩ | ⟨s,rfl⟩
    · rw [insertMonomial_negative_vertical]
      cases b
      · have degree := vertical_quantum w .negative s false
        simp [Sign.exponent, ResolutionLabelDegree.labelWeight] at degree
        rw [degree] at below
        rw [support s (by omega), Bool.and_false]
      · rfl
    · exact insertMonomial_negative_capCup w v s

theorem deleteMonomial_filtered (sign : Sign) {q : Int} {v : Vector (State (rightWord w sign))}
    (support : quantumFiltered q v) : quantumFiltered q (deleteMonomial w sign v) := by
  cases sign
  · intro s below
    rw [deleteMonomial_positive]
    exact support _ (by simpa only [vertical_quantum_positive, ite_true, Int.add_zero] using below)
  · rw [deleteMonomial_negative]
    have x : quantumFiltered (q + 2) (verticalCoefficient w .negative true v) := by
      intro s below
      apply support
      have degree := vertical_quantum w .negative s true
      simp [Sign.exponent, ResolutionLabelDegree.labelWeight] at degree
      omega
    have grid : (0,n) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.le_refl _⟩
    have mult := multiplyAt_filtration grid x
    rw [Int.add_sub_cancel] at mult
    intro s below
    have one : v (vertical w .negative s false) = false := by
      apply support
      have degree := vertical_quantum w .negative s false
      simp [Sign.exponent, ResolutionLabelDegree.labelWeight] at degree
      omega
    change (v (vertical w .negative s false) ^^
      (verticalCoefficient w .negative true v s ^^ multiplyAt (0,n) (verticalCoefficient w .negative true v) s)) = false
    rw [one, x s (by omega), mult s below]
    rfl

theorem contractMonomial_filtered (sign : Sign) {q : Int} {v : Vector (State (rightWord w sign))}
    (support : quantumFiltered q v) : quantumFiltered q (contractMonomial w sign v) := by
  intro t below
  rcases state_cases w sign t with ⟨s,b,rfl⟩ | ⟨s,rfl⟩
  · cases sign
    · rw [contractMonomial_positive_vertical]
      cases b
      · have target := vertical_quantum_positive w s false
        have source := capCup_quantum w .positive s
        rw [target] at below
        simp [Sign.exponent] at source below
        rw [support _ (by omega), Bool.and_false]
      · rfl
    · exact contractMonomial_negative_vertical w v s b
  · cases sign
    · exact contractMonomial_positive_capCup w v s
    · rw [contractMonomial_negative_capCup]
      apply support
      have target := capCup_quantum w .negative s
      have source := vertical_quantum w .negative s true
      simp [Sign.exponent, ResolutionLabelDegree.labelWeight] at target source
      omega

private abbrev homological {a : BraidWord n} (s : State a) : Int := s.bidegree.1

private theorem vertical_homological (sign : Sign) (s : State w) (b : Bool) :
    homological (vertical w sign s b) = homological s :=
  (stabilize_homological w sign _).trans (Int.add_zero _)

private theorem capCup_homological (sign : Sign) (s : State w) :
    homological (capCup w sign s) = homological s + sign.exponent :=
  stabilize_homological w sign (capCupData w s)

private theorem changeCube_homological {a : BraidWord n} {h : Int} {v : Vector (State a)}
    (support : supportedIn homological h v) : supportedIn homological h (changeCube v) := by
  intro t outside
  rw [changeCube_eq_transform, transform, ← Linearization.sum_false (fiber a t.bits)]
  apply Linearization.sum_congr
  intro s member
  have same : homological s = homological t := congrArg (fun bits => homologicalDegree a (codeHeight bits))
    (mem_fiber.mp member)
  rw [support s (same.symm ▸ outside), Bool.false_and]

private theorem insert_homological (sign : Sign) {h : Int} {v : Vector (State w)}
    (support : supportedIn homological h v) : supportedIn homological h (insert w sign v) := by
  intro t outside
  rcases state_cases w sign t with ⟨s,b,rfl⟩ | ⟨s,rfl⟩
  · have off := support s (fun equal => outside ((vertical_homological w sign s b).trans equal))
    cases sign
    · simp [insert, extendVector, vertical, off]
    · rw [insert, extendVertical_vertical, off]
  · cases sign
    · simp [insert, extendVector, capCup, capCupData, selected]
    · rw [insert, extendVertical_capCup]

private theorem delete_homological (sign : Sign) {h : Int} {v : Vector (State (rightWord w sign))}
    (support : supportedIn homological h v) : supportedIn homological h (delete w sign v) := by
  intro s outside
  have off (b : Bool) := support (vertical w sign s b)
    (fun equal => outside ((vertical_homological w sign s b).symm.trans equal))
  cases sign
  · change (v (vertical w .positive s false) ^^ v (vertical w .positive s true)) = false
    rw [off false, off true]
    rfl
  · exact off (!s.color (0,n))

private theorem contract_homological (sign : Sign) {h : Int} {v : Vector (State (rightWord w sign))}
    (support : supportedIn homological h v) : supportedIn homological (h - 1) (contract w sign v) := by
  intro t outside
  rcases state_cases w sign t with ⟨s,b,rfl⟩ | ⟨s,rfl⟩
  · cases sign
    · rw [contract, positiveHomotopy_vertical]
      apply support
      have source := capCup_homological w .positive s
      have target := vertical_homological w .positive s b
      simp [Sign.exponent] at source
      omega
    · rw [contract, negativeHomotopy_vertical]
  · cases sign
    · rw [contract, positiveHomotopy_capCup]
    · rw [contract, negativeHomotopy_capCup, traceVertical]
      have off (b : Bool) : v (vertical w .negative s b) = false := by
        apply support
        have source := vertical_homological w .negative s b
        have target := capCup_homological w .negative s
        simp [Sign.exponent] at target
        omega
      rw [off false, off true]
      rfl

theorem insertMonomial_homological (sign : Sign) {h : Int} {v : Vector (State w)}
    (support : supportedIn homological h v) : supportedIn homological h (insertMonomial w sign v) :=
  changeCube_homological (insert_homological w sign (changeCube_homological support))

theorem deleteMonomial_homological (sign : Sign) {h : Int} {v : Vector (State (rightWord w sign))}
    (support : supportedIn homological h v) : supportedIn homological h (deleteMonomial w sign v) :=
  changeCube_homological (delete_homological w sign (changeCube_homological support))

theorem contractMonomial_homological (sign : Sign) {h : Int} {v : Vector (State (rightWord w sign))}
    (support : supportedIn homological h v) : supportedIn homological (h - 1) (contractMonomial w sign v) :=
  changeCube_homological (contract_homological w sign (changeCube_homological support))

end Jones.Khovanov.StabilizationColors

namespace Jones.Khovanov.Reduction

open Pivot StabilizationColors

variable {n : Nat} (w : BraidWord n) (sign : Sign)

private def stabilizationInsertion : FilteredMap (ofBraid ⟨n,w⟩) (ofBraid ⟨n+1,rightWord w sign⟩) where
  map := insertMonomial w sign
  zeroMap := insertMonomial_zero w sign
  addMap := insertMonomial_add w sign
  filtered := insertMonomial_filtered w sign
  homological := by
    intro h v support
    rw [Int.add_zero]
    exact insertMonomial_homological w sign support

private def stabilizationDeletion : FilteredMap (ofBraid ⟨n+1,rightWord w sign⟩) (ofBraid ⟨n,w⟩) where
  map := deleteMonomial w sign
  zeroMap := deleteMonomial_zero w sign
  addMap := deleteMonomial_add w sign
  filtered := deleteMonomial_filtered w sign
  homological := by
    intro h v support
    rw [Int.add_zero]
    exact deleteMonomial_homological w sign support

private def stabilizationContraction : FilteredMap
    (ofBraid ⟨n+1,rightWord w sign⟩) (ofBraid ⟨n+1,rightWord w sign⟩) (-1) where
  map := contractMonomial w sign
  zeroMap := contractMonomial_zero w sign
  addMap := contractMonomial_add w sign
  filtered := contractMonomial_filtered w sign
  homological := contractMonomial_homological w sign

private def zeroHomotopy (c : FiniteComplex) : FilteredMap c c (-1) where
  map _ := zero
  zeroMap := rfl
  addMap := fun _ _ => (add_self zero).symm
  filtered := fun _ _ _ => rfl
  homological := fun _ _ _ => rfl

/-- Either sign of right stabilization preserves all ordinary reduced
Khovanov bidegrees with their multiplicities. -/
theorem homologyDegrees_stabilize :
    (homologyDegrees ⟨n,w⟩).Perm (homologyDegrees ⟨n+1,rightWord w sign⟩) := by
  let equivalence : GradedHomologyEquivalence (ofBraid ⟨n,w⟩) (ofBraid ⟨n+1,rightWord w sign⟩) :=
    .ofFilteredHomotopy (FilteredLift.monomial _) (FilteredLift.monomial _)
      (stabilizationInsertion w sign) (stabilizationDeletion w sign)
      (insertMonomial_chain w sign) (deleteMonomial_chain w sign)
      (zeroHomotopy _) (stabilizationContraction w sign)
      (by
        intro v
        change Vector (ConcreteCube.State w) at v
        change add ((BarNatanConjugation.monomialComplex w).d (zero : Vector (ConcreteCube.State w))) zero =
          add (deleteMonomial w sign (insertMonomial w sign v)) v
        rw [(BarNatanConjugation.monomialComplex w).map_zero, delete_insertMonomial, add_self, add_self])
      (by
        intro v
        simp only [FilteredLift.monomial, stabilizationInsertion, stabilizationDeletion, stabilizationContraction]
        exact stabilization_homotopy w sign v)
  exact equivalence.degreeTable_perm (braidNormalForm _) (braidNormalForm _)

end Jones.Khovanov.Reduction
