import Proofs.KhovanovIntegralUnitEntries

/-! Any nonzero entry in a canonical-supported row has the cube sign
of its source and crossing. The oriented target has opposite canonical
colors at the two affected arcs. The split correction cannot supply
the monomial X forced on one of those arcs. -/

namespace Jones.Khovanov.IntegralIdempotents

open ConcreteCube ResolutionComponents SmoothingOrientation
open BraidCubeDifferential (leftSource rightSource)
open BarNatanColoring (canonical)
open BarNatanConcreteSaddles (splitAt splitAt_iff correctionRule orientedRows_raised)
open RationalBarNatan (integralSpecialization)

variable {n : Nat} {word : BraidWord n}

private theorem canonical_target_split (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (same : t.bits = (canonical word).bits) : splitAt i s = true := by
  have mixed : ¬ splitAt i t = true := by
    intro join
    have path := (splitAt_iff i t).mp join
    rw [same] at path
    exact canonical_mixed word i ((canonical word).colored path)
  have toggle : splitAt i t = true ↔ ¬ splitAt i s = true := by
    rw [splitAt_iff,splitAt_iff,orientedRows_raised i s t enabled raised]
    exact BarNatanGeometricSaddles.connected_sources_after_switch _ (rowAt_spec word s.bits i)
  exact Classical.byContradiction fun off => mixed (toggle.mpr off)

private theorem canonical_target_color (t : State word) (nonzero : canonicalVector word t ≠ 0)
    {x : Vertex} (vertex : x ∈ closedVertices n (rows word t.bits).length)
    (one : (canonical word).color x = true) : t.color x = true := by
  have same : t.bits = (canonical word).bits := Classical.byContradiction
    fun off => nonzero (canonicalVector_off off)
  obtain ⟨C,circle,member,_⟩ := closedComponents_unique_block (rows word t.bits) vertex
  have valid : (canonical word).labels ∈ ChainBasis.labelings (closedComponents (rows word t.bits)) := by
    rw [same]
    exact (canonical word).valid
  have nz : tensor toMonomial (closedComponents (rows word t.bits)) (canonical word).color t.color ≠ 0 := by
    simpa only [canonicalVector,same,ite_true] using nonzero
  have factor := tensor_factor_ne_zero (rows word t.bits) valid t.valid toMonomial circle member nz
  change toMonomial ((canonical word).color x) (t.color x) ≠ 0 at factor
  simpa [one,toMonomial] using factor

private theorem signedEdge_to_canonical_target (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (detected : canonicalVector word t ≠ 0) (nonzero : signedEdge i s t ≠ 0) :
    signedEdge i s t = CubeSigns.edgeSign s.bits i := by
  have same : t.bits = (canonical word).bits := Classical.byContradiction
    fun off => detected (canonicalVector_off off)
  have splitting := canonical_target_split i s t enabled raised same
  let a := leftSource word i
  let b := rightSource word i
  have correction : correctionRule (splitAt i s) (s.color a) (s.color b) (t.color a) (t.color b) = false := by
    have labels : t.color a = true ∨ t.color b = true := by
      by_cases left : (canonical word).color a = true
      · exact .inl (canonical_target_color t detected (leftSource_mem word t.bits i) left)
      · have right : (canonical word).color b = true := by
          cases off : (canonical word).color b
          · exact False.elim (canonical_mixed word i ((Bool.eq_false_iff.mpr left).trans off.symm))
          · rfl
        exact .inr (canonical_target_color t detected (rightSource_mem word t.bits i) right)
    rcases labels with first | second
    · simp [splitting,correctionRule,BarNatanLocalAlgebra.splitCorrection,first]
    · simp [splitting,correctionRule,BarNatanLocalAlgebra.splitCorrection,second]
  have entry := signedEdge_on i s t enabled raised
  dsimp only [a,b] at correction
  simp only [localRule_expansion,correction,Bool.false_eq_true,ite_false,Int.add_zero] at entry
  by_cases keeps : preservesPassive i s t = true
  · simp only [keeps,ite_true] at entry
    split at entry
    · simpa only [Int.mul_one] using entry
    · exact False.elim (nonzero (by simpa only [Int.mul_zero] using entry))
  · exact False.elim (nonzero (by simpa [keeps] using entry))

/-- The nonzero entries of a fixed source into canonical-supported
targets all have the same sign. The canonical targets share a resolution,
so any such entry comes from the same crossing. -/
theorem integralSpecialization_same_on_canonical_targets (s t u : State word)
    (ct : canonicalVector word t ≠ 0) (cu : canonicalVector word u ≠ 0)
    (nt : integralSpecialization (fun v => if s == v then 1 else 0) t ≠ 0)
    (nu : integralSpecialization (fun v => if s == v then 1 else 0) u ≠ 0) :
    integralSpecialization (fun v => if s == v then 1 else 0) t =
      integralSpecialization (fun v => if s == v then 1 else 0) u := by
  obtain ⟨i,ei,ri,ti⟩ := integralSpecialization_basis_of_nonzero s t nt
  obtain ⟨j,ej,rj,uj⟩ := integralSpecialization_basis_of_nonzero s u nu
  have tb : t.bits = (canonical word).bits := Classical.byContradiction fun h => ct (canonicalVector_off h)
  have ub : u.bits = (canonical word).bits := Classical.byContradiction fun h => cu (canonicalVector_off h)
  have eq := raise_enabled_unique ⟨ei,ri⟩ ⟨ej,tb.trans (ub.symm.trans rj)⟩
  subst j
  rw [ti,uj,signedEdge_to_canonical_target i s t ei ri ct (ti ▸ nt),
    signedEdge_to_canonical_target i s u ej rj cu (uj ▸ nu)]

end Jones.Khovanov.IntegralIdempotents
