import Proofs.BarNatanConjugation
import Proofs.KhovanovFilteredPivot

/-! The monomial Bar–Natan complex is filtered by quantum degree. -/

namespace Jones.Khovanov.BarNatanConjugation

open ConcreteCube Linearization Pivot BarNatanConcreteSaddles
open BarNatanBasisChange (changeCube changeCube_add changeCube_involutive)

variable {n : Nat} {w : BraidWord n}

private theorem changeCube_zero : changeCube (zero : Vector (State w)) = zero := by
  funext t
  simp [changeCube_eq_transform, transform, zero]

def monomialComplex (w : BraidWord n) : Complex (State w) where
  d := extendWith deformedRule
  map_zero := by
    rw [← conjugates_differential, changeCube_zero]
    change changeCube ((BarNatan.complex w).d zero) = zero
    rw [Complex.map_zero, changeCube_zero]
  map_add u v := by
    simp only [← conjugates_differential, changeCube_add]
    rw [show BarNatan.differential (add (changeCube u) (changeCube v)) =
      add (BarNatan.differential (changeCube u)) (BarNatan.differential (changeCube v)) from
      (BarNatan.complex w).map_add _ _, changeCube_add]
  square_zero v := by
    rw [← conjugates_differential, intertwines_differential, BarNatan.differential_square, changeCube_zero]

/-- Cochains supported in quantum degree at least `q`. -/
def quantumFiltered (q : Int) (v : Vector (State w)) : Prop :=
  ∀ s, s.bidegree.2 < q → v s = false

theorem ordinary_filtered {q : Int} {v : Vector (State w)}
    (support : quantumFiltered q v) : quantumFiltered q ((LinearizedCube.complex w).d v) := by
  intro t below
  change sum (states w) (fun s => v s && coefficient (LinearizedCube.differential w s) t) = false
  rw [← sum_false (states w)]
  apply sum_congr
  intro s _
  cases h : coefficient (LinearizedCube.differential w s) t with
  | false => simp
  | true =>
    have ht := LinearizedCube.nonzero_mem_differential h
    have deg := congrArg Prod.snd (LinearizedCube.differential_bidegree ht)
    have hs : s.bidegree.2 < q := deg ▸ below
    simp [support s hs]

theorem correction_raises_filtration {q : Int} {v : Vector (State w)}
    (support : quantumFiltered q v) : quantumFiltered (q + 2) (extendWith correctionRule v) := by
  intro t below
  unfold extendWith
  rw [← sum_false (states w)]
  apply sum_congr
  intro s _
  rw [← sum_false (List.finRange w.length)]
  apply sum_congr
  intro i _
  cases h : edgeCoefficient correctionRule i s t with
  | false => simp
  | true =>
    obtain ⟨enabled, raised, localTerm⟩ := (edgeCoefficient_iff _ _ _ _).mp h
    have deg : t.bidegree.2 = s.bidegree.2 + 2 :=
      congrArg Prod.snd (correction_bidegree i s t enabled raised localTerm)
    have hs : s.bidegree.2 < q := by omega
    simp [support s hs]

theorem monomial_filtered {q : Int} {v : Vector (State w)} (h : quantumFiltered q v) :
    quantumFiltered q ((monomialComplex w).d v) := by
  intro t below
  change extendWith deformedRule v t = false
  rw [extendWith_deformed]
  change (((LinearizedCube.complex w).d v t) ^^ extendWith correctionRule v t) = false
  rw [ordinary_filtered h t below, correction_raises_filtration h t (by omega)]
  rfl

/-- In the first degree of any quantum filtration step, the induced
coefficient is the ordinary Khovanov differential. -/
theorem associated_graded_coefficient {q : Int} {v : Vector (State w)}
    (h : quantumFiltered q v) (t : State w) (ht : t.bidegree.2 = q) :
    (monomialComplex w).d v t = (LinearizedCube.complex w).d v t := by
  change extendWith deformedRule v t = _
  rw [extendWith_deformed]
  change (((LinearizedCube.complex w).d v t) ^^ extendWith correctionRule v t) = _
  rw [correction_raises_filtration h t (by omega), Bool.xor_false]

private def mapCycle {d e : Complex (State w)}
    (chain : ∀ v, changeCube (d.d v) = e.d (changeCube v)) (u : d.Cycle) : e.Cycle :=
  ⟨changeCube u.val, by rw [← chain, u.property, changeCube_zero]⟩

private def mapHomology {d e : Complex (State w)}
    (chain : ∀ v, changeCube (d.d v) = e.d (changeCube v)) (h : d.Homology) : e.Homology :=
  Quotient.lift (fun u => Quotient.mk _ (mapCycle chain u)) (by
    rintro u v ⟨z, hz⟩
    apply Quotient.sound
    refine ⟨changeCube z, ?_⟩
    change e.d (changeCube z) = add (changeCube u.val) (changeCube v.val)
    rw [← chain, hz, changeCube_add]) h

private theorem mapHomology_inverse {d e : Complex (State w)}
    (forward : ∀ v, changeCube (d.d v) = e.d (changeCube v))
    (backward : ∀ v, changeCube (e.d v) = d.d (changeCube v)) (h : d.Homology) :
    mapHomology backward (mapHomology forward h) = h := by
  refine Quotient.inductionOn h fun u => ?_
  change Quotient.mk _ (mapCycle backward (mapCycle forward u)) = Quotient.mk _ u
  exact congrArg (Quotient.mk _) (Subtype.ext (changeCube_involutive u.val))

private theorem toIdempotent_chain (v : Vector (State w)) :
    changeCube ((monomialComplex w).d v) = (BarNatan.complex w).d (changeCube v) :=
  intertwines_differential v

private theorem toMonomial_chain (v : Vector (State w)) :
    changeCube ((BarNatan.complex w).d v) = (monomialComplex w).d (changeCube v) := by
  change changeCube (BarNatan.differential v) = extendWith deformedRule (changeCube v)
  rw [← conjugates_differential, changeCube_involutive]

private def toIdempotent (h : (monomialComplex w).Homology) : (BarNatan.complex w).Homology :=
  mapHomology toIdempotent_chain h

private def toMonomial (h : (BarNatan.complex w).Homology) : (monomialComplex w).Homology :=
  mapHomology toMonomial_chain h

/-- The canonical knot coefficient computed from a class in the filtered basis. -/
def monomialCoefficient (b : Braid) (h : (monomialComplex b.word).Homology) : Bool :=
  BarNatan.canonicalCoefficient b (toIdempotent h)

/-- The class in the filtered complex with the specified canonical coefficient. -/
def monomialClass (b : Braid) (c : Bool) : (monomialComplex b.word).Homology :=
  toMonomial (BarNatan.classOfCoefficient b c)

/-- The monomial cycle obtained from the isolated idempotent generator. -/
def monomialRepresentative (b : Braid) (c : Bool) : (monomialComplex b.word).Cycle :=
  mapCycle toMonomial_chain ⟨BarNatan.project (fun _ => c), BarNatan.project_is_cycle _⟩

@[simp] theorem monomialRepresentative_class (b : Braid) (c : Bool) :
    Quotient.mk _ (monomialRepresentative b c) = monomialClass b c := rfl

@[simp] theorem monomialRepresentative_changeCube (b : Braid) (c : Bool) :
    changeCube (monomialRepresentative b c).val = BarNatan.project (fun _ => c) :=
  changeCube_involutive _

theorem project_canonical_basis (b : Braid) (knot : IsKnot b) :
    BarNatan.project (fun _ : State b.word => true) = basis (BarNatanColoring.canonical b.word) := by
  funext t
  by_cases isolated : BarNatan.firstFree t = none
  · have eq := BarNatanColoring.eq_canonical_of_knot_of_forced b knot t ((BarNatan.firstFree_none_iff t).mp isolated)
    subst t
    simp [BarNatan.project, basis, isolated]
  · have ne : BarNatanColoring.canonical b.word ≠ t := by
      intro eq
      subst t
      exact isolated ((BarNatan.firstFree_none_iff _).mpr (BarNatanColoring.canonical_forced b.word))
    simp [BarNatan.project, basis, isolated, ne]

theorem monomialCoefficient_class (b : Braid) (c : Bool) :
    monomialCoefficient b (monomialClass b c) = c := by
  unfold monomialCoefficient monomialClass toMonomial toIdempotent
  rw [mapHomology_inverse toMonomial_chain toIdempotent_chain,
    BarNatan.canonicalCoefficient_classOfCoefficient]

theorem monomialClass_coefficient (b : Braid) (knot : IsKnot b)
    (h : (monomialComplex b.word).Homology) : monomialClass b (monomialCoefficient b h) = h := by
  unfold monomialClass monomialCoefficient
  rw [BarNatan.classOfCoefficient_canonicalCoefficient b knot]
  unfold toMonomial toIdempotent
  exact mapHomology_inverse _ _ h

/-- The monomial basis change stays within a single cube resolution. -/
theorem changeCube_homological {p : Int} {v : Vector (State w)}
    (h : supportedIn (fun s => s.bidegree.1) p v) :
    supportedIn (fun s => s.bidegree.1) p (changeCube v) := by
  intro t outside
  rw [changeCube_eq_transform]
  unfold transform
  rw [← sum_false (fiber w t.bits)]
  apply sum_congr
  intro s hs
  have degree : s.bidegree.1 = t.bidegree.1 := by
    change homologicalDegree w (codeHeight s.bits) = homologicalDegree w (codeHeight t.bits)
    rw [mem_fiber.mp hs]
  rw [h s (fun h => outside (degree.symm.trans h)), Bool.false_and]

theorem monomialClass_in_degree_zero (b : Braid) (knot : IsKnot b) (value : Bool) :
    (monomialComplex b.word).classInDegree (fun s => s.bidegree.1) 0 (monomialClass b value) := by
  let v : (BarNatan.complex b.word).Cycle :=
    ⟨BarNatan.project (fun _ => value), BarNatan.project_is_cycle _⟩
  refine ⟨mapCycle toMonomial_chain v, changeCube_homological ?_, rfl⟩
  intro s outside
  change BarNatan.project (fun _ => value) s = false
  by_cases isolated : BarNatan.firstFree s = none
  · have eq := BarNatanColoring.eq_canonical_of_knot_of_forced b knot s
      ((BarNatan.firstFree_none_iff s).mp isolated)
    exact (outside (eq ▸ BarNatanColoring.canonical_homological_degree b.word)).elim
  · simp [BarNatan.project, isolated]

theorem monomialCoefficient_zeroClass (b : Braid) :
    monomialCoefficient b (monomialComplex b.word).zeroClass = false := by
  change (changeCube (zero : Vector (State b.word))) (BarNatanColoring.canonical b.word) = false
  rw [changeCube_zero]
  rfl

theorem monomialClass_nonzero (b : Braid) : monomialClass b true ≠ (monomialComplex b.word).zeroClass := by
  intro eq
  exact Bool.false_ne_true ((monomialCoefficient_zeroClass b).symm.trans
    ((congrArg (monomialCoefficient b) eq).symm.trans (monomialCoefficient_class b true)))

end Jones.Khovanov.BarNatanConjugation
