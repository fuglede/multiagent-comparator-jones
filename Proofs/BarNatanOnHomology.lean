import Proofs.KhovanovDeformationTransfer
import Proofs.BarNatanCanonicalClass

/-!
# Bar–Natan on the ordinary reduced braid homology basis

The certified ordinary pivot sequence gives a differential on the
ordinary Khovanov homology basis. It has the Bar–Natan homology, raises
homological degree by one, and raises quantum degree by at least two.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube BarNatanConcreteSaddles Pivot

/-- The filtered braid differential as a deformation of the exact matrix
used by the ordinary homology reducer. -/
def braidDeformation (b : Braid) : Deformation (ofBraid b) where
  total := BarNatanFiltered.complex b.word
  columns := FiniteComplex.cache (states b.word) (fun s t =>
    Linearization.sum (List.finRange b.word.length) (fun i => edgeCoefficient deformedRule i s t))
  columns_correct := fun s t => (FiniteComplex.cache_correct _ _ mem_states s t).trans
    (extendWith_basis deformedRule s t).symm
  homological := by
    intro s t h
    change t.bidegree.1 = s.bidegree.1 + 1
    apply Classical.byContradiction
    intro different
    have support := FiniteComplex.basis_supported State.bidegree s
    have d0 := LinearizedCube.complex_bidegree support t
      (fun eq => different (congrArg Prod.fst eq))
    have d2 := correction_supported support t (fun eq => different (congrArg Prod.fst eq))
    change extendWith deformedRule (basis s) t = true at h
    rw [extendWith_deformed] at h
    change ((LinearizedCube.complex b.word).d (basis s) t ^^
      extendWith correctionRule (basis s) t) = true at h
    rw [d0, d2] at h
    contradiction
  leading := by
    intro s t near
    change t.bidegree.2 < s.bidegree.2 + 2 at near
    have support := FiniteComplex.basis_supported State.bidegree s
    have d2 := correction_supported support t (fun eq => by
      have same := congrArg Prod.snd eq
      change t.bidegree.2 = s.bidegree.2 + 2 at same
      omega)
    change extendWith deformedRule (basis s) t = _
    rw [extendWith_deformed, (ofBraid b).coefficient_eq]
    change ((LinearizedCube.complex b.word).d (basis s) t ^^
      extendWith correctionRule (basis s) t) = _
    rw [d2, Bool.xor_false]
    rfl

/-- Apply exactly the ordinary braid reducer's path to the deformation. -/
def braidTransfer (b : Braid) : Deformation.Transfer (braidDeformation b) (braidNormalForm b).terminal :=
  Deformation.transfer (braidNormalForm b).path (braidDeformation b)

def homologyDeformation (b : Braid) : Deformation (braidNormalForm b).terminal :=
  (braidTransfer b).result

theorem homologyDeformation_rises (b : Braid) {s t : (braidNormalForm b).terminal.Index}
    (h : (homologyDeformation b).total.d (basis s) t = true) :
    let c := (braidNormalForm b).terminal
    (c.degree t).1 = (c.degree s).1 + 1 ∧ (c.degree s).2 + 2 ≤ (c.degree t).2 :=
  (homologyDeformation b).rising_of_ordinary_zero (braidNormalForm b).zeroDifferential h

theorem homologyDeformation_coefficient_rises (b : Braid) {s t : (braidNormalForm b).terminal.Index}
    (h : (homologyDeformation b).coefficient s t = true) :
    let c := (braidNormalForm b).terminal
    (c.degree t).1 = (c.degree s).1 + 1 ∧ (c.degree s).2 + 2 ≤ (c.degree t).2 :=
  homologyDeformation_rises b (((homologyDeformation b).coefficient_eq s t).symm.trans h)

def homologyDeformationCoefficient (b : Braid) (h : (homologyDeformation b).total.Homology) : Bool :=
  BarNatanFiltered.canonicalCoefficient b ((braidTransfer b).lift h)

def homologyDeformationClass (b : Braid) (value : Bool) : (homologyDeformation b).total.Homology :=
  (braidTransfer b).lower (BarNatanFiltered.classOfCoefficient b value)

theorem homologyDeformationCoefficient_class (b : Braid) (value : Bool) :
    homologyDeformationCoefficient b (homologyDeformationClass b value) = value := by
  exact (congrArg (BarNatanFiltered.canonicalCoefficient b)
    ((braidTransfer b).lift_lower (BarNatanFiltered.classOfCoefficient b value))).trans
      (BarNatanFiltered.canonicalCoefficient_classOfCoefficient b value)

theorem homologyDeformationClass_coefficient (b : Braid) (knot : IsKnot b)
    (h : (homologyDeformation b).total.Homology) :
    homologyDeformationClass b (homologyDeformationCoefficient b h) = h := by
  exact (congrArg (braidTransfer b).lower
    (BarNatanFiltered.classOfCoefficient_canonicalCoefficient b knot ((braidTransfer b).lift h))).trans
      ((braidTransfer b).lower_lift h)

theorem length_eq_one_of_zero_and_boolean_homology [DecidableEq α]
    (nodes : List α) (complete : ∀ a, a ∈ nodes) (nodup : nodes.Nodup) (d : Complex α)
    (zeroD : ∀ v, d.d v = zero) (encode : d.Homology → Bool) (decode : Bool → d.Homology)
    (encode_decode : ∀ v, encode (decode v) = v) (decode_encode : ∀ h, decode (encode h) = h) :
    nodes.length = 1 := by
  let represent (v : Vector α) : d.Homology := Quotient.mk _ ⟨v, zeroD v⟩
  have inject (v w : Vector α) (h : encode (represent v) = encode (represent w)) : v = w := by
    have same := (decode_encode (represent v)).symm.trans
      ((congrArg decode h).trans (decode_encode (represent w)))
    have related := Quotient.exact same
    change ∃ x, d.d x = add v w at related
    obtain ⟨x, hx⟩ := related
    rw [zeroD] at hx
    funext a
    have ha := congrFun hx a
    change false = (v a ^^ w a) at ha
    cases hv : v a <;> cases hw : w a <;> first | rfl | rw [hv, hw] at ha; contradiction
  cases hn : nodes with
  | nil =>
    have absent (a : α) : False := by
      have member := complete a
      rw [hn] at member
      exact List.not_mem_nil member
    have same (a b : d.Homology) : a = b := by
      refine Quotient.inductionOn₂ a b (fun x y => ?_)
      apply congrArg (Quotient.mk d.homologySetoid)
      apply Subtype.ext
      funext a
      exact (absent a).elim
    have equal := congrArg encode (same (decode true) (decode false))
    rw [encode_decode, encode_decode] at equal
    contradiction
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have nd := nodup
      rw [hn] at nd
      have ne : a ≠ b := by
        intro same
        exact (List.nodup_cons.mp nd).1 (same ▸ List.mem_cons_self)
      have ab : basis a ≠ (basis b : Vector α) := by
        intro same
        have atA := congrFun same a
        simp [basis, ne.symm] at atA
      have nonzero (i : α) : zero ≠ (basis i : Vector α) := by
        intro same
        have atI := congrFun same i
        simp [zero, basis] at atI
      let v0 := encode (represent zero)
      let va := encode (represent (basis a))
      let vb := encode (represent (basis b))
      have collide : v0 = va ∨ v0 = vb ∨ va = vb := by
        cases v0 <;> cases va <;> cases vb <;> decide
      rcases collide with left | right | between
      · exact (nonzero a (inject zero (basis a) left)).elim
      · exact (nonzero b (inject zero (basis b) right)).elim
      · exact (ab (inject (basis a) (basis b) between)).elim

theorem homology_rank_one_of_zero_deformation (b : Braid) (knot : IsKnot b)
    (zeroD : ∀ v, (homologyDeformation b).total.d v = zero) : (homologyDegrees b).length = 1 := by
  let c := (braidNormalForm b).terminal
  have length := length_eq_one_of_zero_and_boolean_homology c.nodes c.complete c.nodup
    (homologyDeformation b).total zeroD (homologyDeformationCoefficient b) (homologyDeformationClass b)
    (homologyDeformationCoefficient_class b) (homologyDeformationClass_coefficient b knot)
  simpa [homologyDegrees, FiniteComplex.degreeTable] using length

/-- A larger ordinary homology basis for a knot must contain an
adjacent homological pair with quantum separation at least two. -/
theorem exists_rising_pair_of_rank_ne_one (b : Braid) (knot : IsKnot b)
    (rank : (homologyDegrees b).length ≠ 1) :
    ∃ p q r : Int, (p,q) ∈ homologyDegrees b ∧ (p+1,r) ∈ homologyDegrees b ∧ q+2 ≤ r := by
  let c := (braidNormalForm b).terminal
  apply Classical.byContradiction
  intro noPair
  apply rank (homology_rank_one_of_zero_deformation b knot ?_)
  apply c.differential_eq_zero_of_columns_zero
  intro s t
  apply Bool.eq_false_iff.mpr
  intro nonzero
  have ⟨next, rises⟩ := homologyDeformation_rises b nonzero
  have memS : c.degree s ∈ homologyDegrees b := List.mem_map_of_mem (c.complete s)
  have memT : c.degree t ∈ homologyDegrees b := List.mem_map_of_mem (c.complete t)
  apply noPair
  refine ⟨(c.degree s).1, (c.degree s).2, (c.degree t).2, memS, ?_, rises⟩
  rw [← next]
  exact memT

theorem homology_rank_one_of_no_rising_pair (b : Braid) (knot : IsKnot b)
    (noPair : ¬∃ p q r : Int, (p,q) ∈ homologyDegrees b ∧ (p+1,r) ∈ homologyDegrees b ∧ q+2 ≤ r) :
    (homologyDegrees b).length = 1 := by
  apply Classical.byContradiction
  exact fun larger => noPair (exists_rising_pair_of_rank_ne_one b knot larger)

end Jones.Khovanov.Reduction
