import Proofs.KhovanovBarNatanPages
import Proofs.KhovanovHomologyQuantumParity
import Proofs.KhovanovFirstBarNatanDifferential

/-! A concrete three-term representative for a nonzero third
Bar–Natan differential. -/

namespace Jones.Khovanov.BarNatanConjugation

open ConcreteCube Linearization Pivot Reduction

variable {n : Nat} {word : BraidWord n}

private abbrev quantum (s : State word) := s.bidegree.2
private abbrev ordinary (word : BraidWord n) := LinearizedCube.complex word

private def quantumPart (q : Int) (v : Vector (State word)) : Vector (State word) :=
  fun s => if quantum s = q then v s else false

private theorem quantumPart_supported (q : Int) (v : Vector (State word)) :
    supportedIn quantum q (quantumPart q v) := fun _ h => ite_eq_right h

private theorem supported_quantum_above {q p : Int} {v : Vector (State word)}
    (support : supportedIn quantum q v) (le : p ≤ q) : Above quantum p v :=
  fun s low => support s (by omega)

private theorem map_quantum_supported (map : Vector (State word) → Vector (State word)) (step : Int)
    (linear : ∀ u v, map (add u v) = add (map u) (map v))
    (basisDegree : ∀ s, supportedIn quantum (quantum s + step) (map (basis s)))
    {q : Int} {v : Vector (State word)} (support : supportedIn quantum q v) :
    supportedIn quantum (q+step) (map v) := by
  intro t outside
  have additive (a b : Vector (State word)) : map (add a b) t = (map a t ^^ map b t) :=
    congrFun (linear a b) t
  rw [FiniteComplex.evaluate_columns (states word) (states_nodup word) mem_states (fun x => map x t) additive,
    ← sum_false (states word)]
  apply sum_congr
  intro s _
  by_cases source : quantum s = q
  · rw [basisDegree s t (by rwa [source]), Bool.and_false]
  · rw [support s source, Bool.false_and]

private theorem basis_bidegree (s : State word) : supportedIn State.bidegree s.bidegree (basis s) :=
  fun _ outside => decide_eq_false (fun eq : s = _ => outside (eq ▸ rfl))

private theorem ordinary_quantum_supported {q : Int} {v : Vector (State word)} (support : supportedIn quantum q v) :
    supportedIn quantum q ((ordinary word).d v) := by
  have shifted := map_quantum_supported (ordinary word).d 0 (ordinary word).map_add (fun s t outside =>
    LinearizedCube.complex_bidegree (basis_bidegree s) t
      (fun eq => outside (by simpa only [Int.add_zero] using congrArg Prod.snd eq))) support
  simpa only [Int.add_zero] using shifted

private theorem correction_quantum_supported {q : Int} {v : Vector (State word)} (support : supportedIn quantum q v) :
    supportedIn quantum (q+2) (correction v) :=
  map_quantum_supported correction 2 correction_add (fun s t outside =>
    BarNatanConcreteSaddles.correction_supported (basis_bidegree s) t
      (fun eq => outside (congrArg Prod.snd eq))) support

private theorem supported_zero_of_above {q : Int} {v : Vector (State word)}
    (support : supportedIn quantum q v) (above : Above quantum (q+1) v) : v = zero := by
  funext t
  by_cases same : quantum t = q
  · exact above t (by omega)
  · exact support t same

private theorem low_term_zero {q : Int} {a b : Vector (State word)}
    (support : supportedIn quantum q a) (high : Above quantum (q+1) b)
    (sumHigh : Above quantum (q+1) (add a b)) : a = zero := by
  have aHigh := sumHigh.add high
  rw [add_assoc, add_self, add_zero] at aHigh
  exact supported_zero_of_above support aHigh

private theorem eq_of_add_zero {a b : Vector (State word)} (same : add a b = zero) : a = b := by
  have cancel := congrArg (fun x => add x b) same
  rwa [add_assoc, add_self, add_zero, zero_add] at cancel

/-- A degree-six correction consists of three supported cochains. Its
output must remain outside the earlier boundary space of the page. -/
structure ThirdCorrection (word : BraidWord n) (q : Int) where
  source : Vector (State word)
  firstLift : Vector (State word)
  secondLift : Vector (State word)
  source_degree : supportedIn quantum q source
  first_degree : supportedIn quantum (q+2) firstLift
  second_degree : supportedIn quantum (q+4) secondLift
  closed : (ordinary word).d source = zero
  lift_first : (ordinary word).d firstLift = correction source
  lift_second : (ordinary word).d secondLift = correction firstLift
  output_nonzero : ¬ ∃ w, Above quantum (q+1) w ∧
    Above quantum (q+7) (add (correction secondLift) ((monomialComplex word).d w))

private theorem expand_monomial (z u v : Vector (State word)) :
    (monomialComplex word).d (add z (add u v)) =
      add ((ordinary word).d z) (add (add ((ordinary word).d u) (correction z))
        (add (add ((ordinary word).d v) (correction u)) (correction v))) := by
  rw [(monomialComplex word).map_add, (monomialComplex word).map_add, monomial_eq_ordinary_add_correction z,
    monomial_eq_ordinary_add_correction u, monomial_eq_ordinary_add_correction v]
  funext t
  simp only [Pivot.add, Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

/-- The output of a concrete three-term correction gives the nonzero
third differential in the filtered quotient. -/
theorem ThirdCorrection.nonzero_differential {q : Int} (certificate : ThirdCorrection word q) :
    ∃ x : FilteredPage (monomialComplex word) quantum 6 q,
      x.differential ≠ FilteredPage.zero (monomialComplex word) quantum 6 (q+6) := by
  let c := monomialComplex word
  let z := add certificate.source (add certificate.firstLift certificate.secondLift)
  have dZ : c.d z = correction certificate.secondLift := by
    change (monomialComplex word).d _ = _
    rw [expand_monomial, certificate.closed, certificate.lift_first, certificate.lift_second,
      add_self, add_self, zero_add, zero_add, zero_add]
  have above : Above quantum q z := (supported_quantum_above certificate.source_degree (Int.le_refl _)).add
    ((supported_quantum_above certificate.first_degree (by omega)).add (supported_quantum_above certificate.second_degree (by omega)))
  have dAbove : Above quantum (q+6) (c.d z) := by
    rw [dZ]
    exact supported_quantum_above (correction_quantum_supported certificate.second_degree) (by omega)
  refine ⟨FilteredPage.ofCycle ⟨z, above, dAbove⟩, ?_⟩
  intro trivial
  obtain ⟨w, wAbove, hides⟩ := Quotient.exact trivial
  change Above quantum (q+6-6+1) w at wAbove
  change Above quantum (q+6+1) (add (add (c.d z) zero) (c.d w)) at hides
  rw [dZ, add_zero] at hides
  exact certificate.output_nonzero ⟨w, wAbove.lower (by omega), hides.lower (by omega)⟩

/-- Any nonzero third differential of a knot admits a three-term
correction in quantum degrees q, q+2, and q+4. -/
theorem thirdCorrection_of_nonzero_differential (b : Braid) (knot : IsKnot b) (q : Int)
    (x : FilteredPage (monomialComplex b.word) quantum 6 q)
    (active : x.differential ≠ FilteredPage.zero (monomialComplex b.word) quantum 6 (q+6)) :
    Nonempty (ThirdCorrection b.word q) := by
  let c := monomialComplex b.word
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  have qEven : q % 2 = 0 := by
    apply Classical.byContradiction
    intro odd
    have high : Above quantum (q+1) z.val := by
      intro t below
      have even := state_quantum_even b knot t
      change quantum t % 2 = 0 at even
      exact z.property.1 t (by omega)
    have trivial : FilteredPage.ofCycle z = FilteredPage.zero c quantum 6 q := by
      apply Quotient.sound
      exact ⟨zero, above_zero _ _, by
        change Above quantum (q+1) (add (add z.val zero) (c.d zero))
        rw [c.map_zero, add_zero, add_zero]
        exact high⟩
    exact active ((congrArg FilteredPage.differential trivial).trans FilteredPage.differential_zero)
  let z₀ := quantumPart q z.val
  let z₂ := quantumPart (q+2) z.val
  let z₄ := quantumPart (q+4) z.val
  let normalized := add z₀ (add z₂ z₄)
  have sourceSupport : supportedIn quantum q z₀ := quantumPart_supported q z.val
  have firstSupport : supportedIn quantum (q+2) z₂ := quantumPart_supported (q+2) z.val
  have secondSupport : supportedIn quantum (q+4) z₄ := quantumPart_supported (q+4) z.val
  have high : Above quantum (q+6) (add z.val normalized) := by
    intro t below
    have even := state_quantum_even b knot t
    change quantum t % 2 = 0 at even
    have cases : quantum t < q ∨ quantum t = q ∨ quantum t = q+2 ∨ quantum t = q+4 := by omega
    change (z.val t ^^ (z₀ t ^^ (z₂ t ^^ z₄ t))) = false
    rcases cases with low | atZero | atTwo | atFour
    · have off₀ : quantum t ≠ q := by omega
      have off₂ : quantum t ≠ q+2 := by omega
      have off₄ : quantum t ≠ q+4 := by omega
      rw [z.property.1 t low, sourceSupport t off₀, firstSupport t off₂, secondSupport t off₄]
      rfl
    · have off₂ : quantum t ≠ q+2 := by omega
      have off₄ : quantum t ≠ q+4 := by omega
      rw [show z₀ t = z.val t from ite_eq_left atZero, firstSupport t off₂, secondSupport t off₄,
        Bool.false_xor, Bool.xor_false, Bool.xor_self]
    · have off₀ : quantum t ≠ q := by omega
      have off₄ : quantum t ≠ q+4 := by omega
      rw [sourceSupport t off₀, show z₂ t = z.val t from ite_eq_left atTwo, secondSupport t off₄,
        Bool.xor_false, Bool.false_xor, Bool.xor_self]
    · have off₀ : quantum t ≠ q := by omega
      have off₂ : quantum t ≠ q+2 := by omega
      rw [sourceSupport t off₀, firstSupport t off₂, show z₄ t = z.val t from ite_eq_left atFour,
        Bool.false_xor, Bool.false_xor, Bool.xor_self]
  have dHigh := monomial_filtered high
  change Above quantum (q+6) (c.d (add z.val normalized)) at dHigh
  rw [c.map_add] at dHigh
  have dNormalized : Above quantum (q+6) (c.d normalized) := by
    have cancel := z.property.2.add dHigh
    change Above quantum (q+6) (add (c.d z.val) (add (c.d z.val) (c.d normalized))) at cancel
    rwa [← add_assoc, add_self, zero_add] at cancel
  let a₀ := (ordinary b.word).d z₀
  let a₂ := add ((ordinary b.word).d z₂) (correction z₀)
  let a₄ := add ((ordinary b.word).d z₄) (correction z₂)
  let a₆ := correction z₄
  have expansion : c.d normalized = add a₀ (add a₂ (add a₄ a₆)) := expand_monomial z₀ z₂ z₄
  have a₀Supp : supportedIn quantum q a₀ := ordinary_quantum_supported sourceSupport
  have a₂Supp : supportedIn quantum (q+2) a₂ :=
    (ordinary_quantum_supported firstSupport).add (correction_quantum_supported sourceSupport)
  have a₄Supp : supportedIn quantum (q+4) a₄ := by
    have eq : q+2+2 = q+4 := by omega
    exact (ordinary_quantum_supported secondSupport).add (eq ▸ correction_quantum_supported firstSupport)
  have a₆Supp : supportedIn quantum (q+6) a₆ := by
    have eq : q+4+2 = q+6 := by omega
    exact eq ▸ correction_quantum_supported secondSupport
  have tail (p : Int) (le : p ≤ q+4) : Above quantum p (add a₄ a₆) :=
    (supported_quantum_above a₄Supp le).add (supported_quantum_above a₆Supp (by omega))
  rw [expansion] at dNormalized
  have a₀Zero : a₀ = zero := low_term_zero a₀Supp ((supported_quantum_above a₂Supp (by omega : q+1 ≤ q+2)).add
    (tail (q+1) (by omega))) (dNormalized.lower (by omega))
  rw [a₀Zero, zero_add] at dNormalized
  have a₂Zero : a₂ = zero := low_term_zero a₂Supp (tail (q+2+1) (by omega)) (dNormalized.lower (by omega))
  rw [a₂Zero, zero_add] at dNormalized
  have a₄Zero : a₄ = zero := low_term_zero a₄Supp (supported_quantum_above a₆Supp (by omega))
    (dNormalized.lower (by omega))
  have normalizedAbove : Above quantum q normalized := (supported_quantum_above sourceSupport (Int.le_refl _)).add
    ((supported_quantum_above firstSupport (by omega)).add (supported_quantum_above secondSupport (by omega)))
  have image : c.d normalized = a₆ := by rw [expansion, a₀Zero, a₂Zero, a₄Zero, zero_add, zero_add, zero_add]
  let z' : PageCycle c quantum 6 q := ⟨normalized, normalizedAbove, by
    rw [image]; exact supported_quantum_above a₆Supp (Int.le_refl _)⟩
  have same : FilteredPage.ofCycle z = FilteredPage.ofCycle z' := by
    apply Quotient.sound
    refine ⟨zero, above_zero _ _, ?_⟩
    change Above quantum (q+1) (add (add z.val normalized) (c.d zero))
    rw [c.map_zero, add_zero]
    exact high.lower (by omega)
  refine ⟨⟨z₀,z₂,z₄,sourceSupport,firstSupport,secondSupport,a₀Zero,eq_of_add_zero a₂Zero,eq_of_add_zero a₄Zero,?_⟩⟩
  rintro ⟨w, wAbove, hides⟩
  apply active
  refine (congrArg FilteredPage.differential same).trans ?_
  apply Quotient.sound
  refine ⟨w, wAbove.lower (by omega), ?_⟩
  change Above quantum (q+6+1) (add (add (c.d normalized) zero) (c.d w))
  rw [image, add_zero]
  exact hides.lower (by omega)

/-- The quotient differential has a nonzero value in quantum degree q
exactly when the corresponding three-term correction exists. -/
theorem thirdCorrection_nonempty_iff (b : Braid) (knot : IsKnot b) (q : Int) :
    Nonempty (ThirdCorrection b.word q) ↔
      ∃ x : FilteredPage (monomialComplex b.word) quantum 6 q,
        x.differential ≠ FilteredPage.zero (monomialComplex b.word) quantum 6 (q+6) :=
  ⟨fun ⟨certificate⟩ => certificate.nonzero_differential,
    fun ⟨x,active⟩ => thirdCorrection_of_nonzero_differential b knot q x active⟩

end Jones.Khovanov.BarNatanConjugation
