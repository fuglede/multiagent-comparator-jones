import Proofs.BarNatanMirrorPairing
import Proofs.BarNatanDegreePairing

/-! Mirror sign reversal negates the canonical quantum filtration level. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube Pivot BarNatanConjugation Reduction

private theorem pair_cycles_left {w : BraidWord n} {v u : (monomialComplex w).Cycle}
    (eq : Quotient.mk (monomialComplex w).homologySetoid v = Quotient.mk _ u)
    (z : (monomialComplex (mirrorWord w)).Cycle) :
    monomialPair v.val z.val = monomialPair u.val z.val := by
  obtain ⟨a, boundary⟩ := Quotient.exact eq
  have h := congrArg (fun x => monomialPair x z.val) boundary
  change monomialPair ((monomialComplex w).d a) z.val = monomialPair (add v.val u.val) z.val at h
  rw [monomialPair_differential, z.property, monomialPair_zero_right, monomialPair_add_left] at h
  cases h₁ : monomialPair v.val z.val <;> cases h₂ : monomialPair u.val z.val <;> simp_all

private theorem pair_cycles_right {w : BraidWord n} (v : (monomialComplex w).Cycle)
    {z y : (monomialComplex (mirrorWord w)).Cycle}
    (eq : Quotient.mk (monomialComplex (mirrorWord w)).homologySetoid z = Quotient.mk _ y) :
    monomialPair v.val z.val = monomialPair v.val y.val := by
  obtain ⟨a, boundary⟩ := Quotient.exact eq
  have h := congrArg (monomialPair v.val) boundary
  change monomialPair v.val ((monomialComplex (mirrorWord w)).d a) = monomialPair v.val (add z.val y.val) at h
  rw [← monomialPair_differential, v.property, monomialPair_zero_left, monomialPair_add_right] at h
  cases h₁ : monomialPair v.val z.val <;> cases h₂ : monomialPair v.val y.val <;> simp_all

private theorem pair_representatives (b : Braid) (knot : IsKnot b) (c : Bool) :
    monomialPair (monomialRepresentative b true).val (monomialRepresentative (mirror b) c).val = c := by
  unfold monomialPair
  rw [monomialRepresentative_changeCube, project_canonical_basis b knot]
  change dot (states b.word) (basis (BarNatanColoring.canonical b.word))
    (fun s => BarNatanBasisChange.changeCube (monomialRepresentative (mirror b) c).val (mirrorState s)) = c
  rw [dot_basis _ (states_nodup _) (mem_states _)]
  have change := congrFun (monomialRepresentative_changeCube (mirror b) c) (mirrorState (BarNatanColoring.canonical b.word))
  rw [change]
  change BarNatan.project (word := mirrorWord b.word) (fun _ => c) (mirrorState (BarNatanColoring.canonical b.word)) = c
  rw [mirror_canonical]
  have isolated : BarNatan.firstFree (BarNatanColoring.canonical (mirrorWord b.word)) = none :=
    (BarNatan.firstFree_none_iff _).mpr (BarNatanColoring.canonical_forced _)
  simp [BarNatan.project, isolated]

private theorem pair_canonical_right (b : Braid) (knot : IsKnot b)
    (v : (monomialComplex b.word).Cycle) (hv : Quotient.mk _ v = monomialClass b true)
    (z : (monomialComplex (mirror b).word).Cycle) :
    monomialPair v.val z.val = monomialCoefficient (mirror b) (Quotient.mk _ z) := by
  let u := monomialRepresentative b true
  let c := monomialCoefficient (mirror b) (Quotient.mk _ z)
  have left : Quotient.mk (monomialComplex b.word).homologySetoid v = Quotient.mk _ u :=
    hv.trans (monomialRepresentative_class b true).symm
  have right : Quotient.mk (monomialComplex (mirror b).word).homologySetoid z =
      Quotient.mk _ (monomialRepresentative (mirror b) c) :=
    (monomialClass_coefficient (mirror b) ((mirror_knot b).mpr knot) _).symm.trans
      (monomialRepresentative_class (mirror b) c).symm
  exact (pair_cycles_left left z).trans ((pair_cycles_right u right).trans (pair_representatives b knot c))

private theorem canonical_evaluation (b : Braid) (knot : IsKnot b) :
    ∃ (q : Int), (∀ r, canonicalClassAbove b r ↔ r ≤ q) ∧
      Nonempty (FilteredEvaluation (monomialComplex b.word) (fun s => s.bidegree.2) q (monomialClass b true)) := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  obtain ⟨q,_,_,levels,⟨eval⟩⟩ := degree_pairing_with_evaluation c.nodes c.nodup c.complete c.degree
    (transferredOneCoordinate b knot) m.homologicalShift m.raises
    (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  refine ⟨q, fun r => m.classAbove_iff.trans (levels r), ?_⟩
  refine ⟨{ evaluate := fun v => eval.evaluate (m.lowerVector v)
            linear := fun u v => (congrArg eval.evaluate (m.lower_add u v)).trans (eval.linear _ _)
            boundary := fun v => (congrArg eval.evaluate (m.lower_chain v)).trans (eval.boundary _)
            above := fun hv => eval.above (m.lower_above hv)
            detects := ?_ }⟩
  intro v rep
  let lower : m.transferred.Cycle :=
    ⟨m.lowerVector v.val, (m.lower_chain v.val).symm.trans
      ((congrArg m.lowerVector v.property).trans m.lower_zero)⟩
  exact eval.detects lower ((m.lower_representative v).trans (congrArg m.fromOriginal rep))

private theorem basis_false {w : BraidWord n} {s t : State w} (ne : s ≠ t) : basis s t = false :=
  decide_eq_false ne

/-- The nonzero canonical class of the sign-reversed braid lies in
exactly the opposite quantum filtration level. -/
theorem canonical_mirror_filtration (b : Braid) (knot : IsKnot b) :
    ∃ q : Int, (∀ r, canonicalClassAbove b r ↔ r ≤ q) ∧
      ∀ r, canonicalClassAbove (mirror b) r ↔ r ≤ -q := by
  obtain ⟨q,level,⟨eval⟩⟩ := canonical_evaluation b knot
  refine ⟨q, level, fun r => ?_⟩
  constructor
  · rintro ⟨z,hz,zrep⟩
    obtain ⟨v,hv,vrep⟩ := (level q).mpr (Int.le_refl q)
    apply Int.le_of_not_gt
    intro high
    have vanishes := monomialPair_above hv hz (by omega)
    have coefficient := pair_canonical_right b knot v vrep z
    have nonzero := (congrArg (monomialCoefficient (mirror b)) zrep).trans (monomialCoefficient_class (mirror b) true)
    exact Bool.false_ne_true (vanishes.symm.trans (coefficient.trans nonzero))
  · intro below
    let a (s : State b.word) := eval.evaluate (basis s)
    have dot_eval (v : Vector (State b.word)) : dot (states b.word) v a = eval.evaluate v :=
      (FiniteComplex.evaluate_columns (states b.word) (states_nodup b.word) mem_states eval.evaluate eval.linear v).symm
    have closes : ∀ v, dot (states b.word) ((monomialComplex b.word).d v) a = false :=
      fun v => (dot_eval _).trans (eval.boundary v)
    let z : (monomialComplex (mirror b).word).Cycle := ⟨dualize a, dualize_cycle closes⟩
    let v := monomialRepresentative b true
    have atZ : monomialPair v.val z.val = true :=
      (monomialPair_dualize _ _).trans ((dot_eval _).trans (eval.detects _ (monomialRepresentative_class b true)))
    have nonzero := (pair_canonical_right b knot v (monomialRepresentative_class b true) z).symm.trans atZ
    have zRep : Quotient.mk _ z = monomialClass (mirror b) true :=
      (monomialClass_coefficient (mirror b) ((mirror_knot b).mpr knot) _).symm.trans
        (congrArg (monomialClass (mirror b)) nonzero)
    have support : quantumFiltered (-q) z.val := by
      apply dualize_filtration
      intro s hs
      apply eval.above
      intro t ht
      have consistent : s ≠ t := by
        intro eq
        have threshold : q + 1 ≤ s.bidegree.2 := by omega
        have low : s.bidegree.2 < q + 1 := by rw [eq]; exact ht
        exact (Int.not_lt_of_ge threshold) low
      exact basis_false (w := b.word) consistent
    exact ⟨z, fun s hs => support s (Int.lt_of_lt_of_le hs below), zRep⟩

/-- If the filtration agrees with that of the mirror presentation, rank
three is excluded for a unit-Jones knot. -/
theorem rank_one_or_at_least_five_of_mirror_filtration (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (same : ∀ r, canonicalClassAbove b r ↔ canonicalClassAbove (mirror b) r) :
    (homologyDegrees b).length = 1 ∨ 5 ≤ (homologyDegrees b).length := by
  obtain ⟨q,level,mirrorLevel⟩ := canonical_mirror_filtration b knot
  have qSmall : q ≤ -q := (mirrorLevel q).mp ((same q).mp ((level q).mpr (Int.le_refl _)))
  have qLarge : -q ≤ q := (level (-q)).mp ((same (-q)).mpr ((mirrorLevel (-q)).mpr (Int.le_refl _)))
  exact rank_one_or_at_least_five_of_canonical_filtration b knot unit
    ((level (-1)).mpr (by omega)) (fun h => by have := (level 2).mp h; omega)

end Jones.Khovanov.MirrorCube
