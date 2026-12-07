import Proofs.BarNatanFilteredComplex
import Proofs.KhovanovReduction

/-! The quantum-rise-two Bar–Natan correction induces a differential on ordinary homology. -/

namespace Jones.Khovanov.BarNatanConjugation

open ConcreteCube Linearization Pivot Reduction BarNatanConcreteSaddles

variable {n : Nat} {w : BraidWord n}

private abbrev ordinary (w : BraidWord n) := LinearizedCube.complex w

/-- The quantum-rise-two part of the Bar–Natan differential. -/
def correction (v : Vector (State w)) : Vector (State w) := extendWith correctionRule v

theorem correction_add (u v : Vector (State w)) : correction (add u v) = add (correction u) (correction v) := by
  funext t
  simp only [correction, extendWith, add, Bool.and_xor_distrib_right, sum_xor]

theorem correction_zero : correction (zero : Vector (State w)) = zero := by
  funext t
  simp [correction, extendWith, zero]

theorem monomial_eq_ordinary_add_correction (v : Vector (State w)) :
    (monomialComplex w).d v = add ((ordinary w).d v) (correction v) :=
  extendWith_deformed v

private theorem expanded_square (v : Vector (State w)) :
    add (add ((ordinary w).d (correction v)) (correction ((ordinary w).d v))) (correction (correction v)) = zero := by
  have square := (monomialComplex w).square_zero v
  rw [monomial_eq_ordinary_add_correction ((monomialComplex w).d v), monomial_eq_ordinary_add_correction v,
    (ordinary w).map_add, correction_add, (ordinary w).square_zero, zero_add, ← add_assoc] at square
  exact square

private theorem correction_square_on_basis (s : State w) : correction (correction (basis s)) = zero := by
  let g := s.bidegree
  have support : supportedIn State.bidegree (g.1, g.2) (basis s) := by
    intro t outside
    exact decide_eq_false (fun equal : s = t => outside (equal ▸ rfl))
  have left := LinearizedCube.complex_bidegree (correction_supported support)
  have right := correction_supported (LinearizedCube.complex_bidegree support)
  have top := correction_supported (correction_supported support)
  funext t
  by_cases topDegree : t.bidegree = ((g.1+1)+1, (g.2+2)+2)
  · have lowerLeft : t.bidegree ≠ ((g.1+1)+1, g.2+2) := by
      intro same
      have contradiction := congrArg Prod.snd (topDegree.symm.trans same)
      dsimp at contradiction
      omega
    have atT := congrFun (expanded_square (basis s)) t
    change ((_ ^^ _) ^^ correction (correction (basis s)) t) = false at atT
    have lzero : (ordinary w).d (correction (basis s)) t = false := left t lowerLeft
    have rzero : correction ((ordinary w).d (basis s)) t = false := right t lowerLeft
    rwa [lzero, rzero, Bool.false_xor, Bool.false_xor] at atT
  · exact top t topDegree

theorem correction_square (v : Vector (State w)) : correction (correction v) = zero := by
  funext t
  change correction (correction v) t = false
  let evaluate (u : Vector (State w)) := correction (correction u) t
  have additive (u u' : Vector (State w)) : evaluate (add u u') = (evaluate u ^^ evaluate u') := by
    unfold evaluate
    rw [correction_add, correction_add]
    rfl
  change evaluate v = false
  rw [FiniteComplex.evaluate_columns (states w) (states_nodup w) mem_states evaluate additive, ← sum_false (states w)]
  apply sum_congr
  intro s _
  have zero := congrFun (correction_square_on_basis s) t
  change evaluate (basis s) = false at zero
  rw [zero, Bool.and_false]

theorem correction_commutes (v : Vector (State w)) :
    (ordinary w).d (correction v) = correction ((ordinary w).d v) := by
  have sum := expanded_square v
  rw [correction_square, add_zero] at sum
  funext t
  have atT := congrFun sum t
  change (((ordinary w).d (correction v) t) ^^ correction ((ordinary w).d v) t) = false at atT
  cases a : (ordinary w).d (correction v) t <;> cases b : correction ((ordinary w).d v) t <;> simp_all

private def correctionCycle (v : (ordinary w).Cycle) : (ordinary w).Cycle :=
  ⟨correction v.val, by rw [correction_commutes, v.property, correction_zero]⟩

/-- The first quantum-raising Bar–Natan differential on ordinary homology. -/
def firstDifferential : (ordinary w).Homology → (ordinary w).Homology :=
  Quotient.lift (fun v => Quotient.mk _ (correctionCycle v)) (by
    rintro u v ⟨z, boundary⟩
    apply Quotient.sound
    refine ⟨correction z, ?_⟩
    change (ordinary w).d (correction z) = add (correction u.val) (correction v.val)
    rw [correction_commutes, boundary, correction_add])

theorem firstDifferential_zero :
    firstDifferential (ordinary w).zeroClass = (ordinary w).zeroClass := by
  exact congrArg (Quotient.mk _) (Subtype.ext correction_zero)

theorem firstDifferential_square (h : (ordinary w).Homology) :
    firstDifferential (firstDifferential h) = (ordinary w).zeroClass := by
  refine Quotient.inductionOn h fun z => ?_
  exact congrArg (Quotient.mk _) (Subtype.ext (correction_square z.val))

theorem firstDifferential_degree (b : Braid) (p q : Int) {h : (ordinary b.word).Homology}
    (degree : (ofBraid b).hasDegree (p, q) h) : (ofBraid b).hasDegree (p+1, q+2) (firstDifferential h) := by
  obtain ⟨z, rfl, supported⟩ := degree
  exact ⟨correctionCycle z, rfl, correction_supported supported⟩

end Jones.Khovanov.BarNatanConjugation
