import Proofs.KhovanovIntegralUnitEntries

/-! A source contributes to at most one row supported by the canonical
vector. The oriented target has opposite canonical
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

private theorem canonical_saddle_monomial (i : Fin word.length) :
    (canonical word).color (leftSource word i) = true ∨
      (canonical word).color (rightSource word i) = true := by
  by_cases left : (canonical word).color (leftSource word i) = true
  · exact .inl left
  · right
    cases off : (canonical word).color (rightSource word i)
    · exact False.elim (canonical_mixed word i ((Bool.eq_false_iff.mpr left).trans off.symm))
    · rfl

private theorem canonical_target_ordinary (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (detected : canonicalVector word t ≠ 0) (nonzero : signedEdge i s t ≠ 0) :
    preservesPassive i s t = true ∧
      FourTailFaces.saddleRule true (s.color (leftSource word i)) (s.color (rightSource word i))
        (t.color (leftSource word i)) (t.color (rightSource word i)) = true := by
  have same : t.bits = (canonical word).bits := Classical.byContradiction
    fun off => detected (canonicalVector_off off)
  have splitting := canonical_target_split i s t enabled raised same
  let a := leftSource word i
  let b := rightSource word i
  have correction : correctionRule (splitAt i s) (s.color a) (s.color b) (t.color a) (t.color b) = false := by
    rcases canonical_saddle_monomial i with first | second
    · have label := canonical_target_color t detected (leftSource_mem word t.bits i) first
      simp [splitting,correctionRule,BarNatanLocalAlgebra.splitCorrection,a,label]
    · have label := canonical_target_color t detected (rightSource_mem word t.bits i) second
      simp [splitting,correctionRule,BarNatanLocalAlgebra.splitCorrection,b,label]
  have entry := signedEdge_on i s t enabled raised
  dsimp only [a,b] at correction
  simp only [localRule_expansion,correction,Bool.false_eq_true,ite_false,Int.add_zero] at entry
  rw [splitting] at entry
  by_cases keeps : preservesPassive i s t = true
  · refine ⟨keeps,?_⟩
    simp only [keeps,ite_true] at entry
    split at entry
    · assumption
    · exact False.elim (nonzero (by simpa only [Int.mul_zero] using entry))
  · exact False.elim (nonzero (by simpa [keeps] using entry))

private theorem ordinary_split_label (a b x y : Bool)
    (ordinary : FourTailFaces.saddleRule true a b x y = true) :
    (x = true → y = a) ∧ (y = true → x = a) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [FourTailFaces.saddleRule]

private theorem passive_color_eq (i : Fin word.length) (s t : State word)
    (passive : preservesPassive i s t = true) {x : Vertex}
    (grid : x ∈ closedVertices n (rows word s.bits).length)
    (outside : BraidFaceQuotient.outsideSaddle (closedEdges (rows word s.bits))
      (leftSource word i) (rightSource word i) x) : s.color x = t.color x := by
  have left := Bool.eq_false_iff.mpr
    (fun h => outside.1 ((SaddleEnumeration.sameCircle_iff_connected _
      (leftSource_mem word s.bits i)).mp h))
  have right := Bool.eq_false_iff.mpr
    (fun h => outside.2 ((SaddleEnumeration.sameCircle_iff_connected _
      (rightSource_mem word s.bits i)).mp h))
  exact beq_iff_eq.mp (by simpa only [left,right,Bool.false_or] using List.all_eq_true.mp passive x grid)

private theorem canonical_targets_eq_of_saddle (i : Fin word.length) (s t u : State word)
    (enabled : s.bits i = false) (rt : t.bits = raise s.bits i) (ru : u.bits = raise s.bits i)
    (ct : canonicalVector word t ≠ 0) (cu : canonicalVector word u ≠ 0)
    (nt : signedEdge i s t ≠ 0) (nu : signedEdge i s u ≠ 0) : t = u := by
  let a := leftSource word i
  let b := rightSource word i
  obtain ⟨pt,st⟩ := canonical_target_ordinary i s t enabled rt ct nt
  obtain ⟨pu,su⟩ := canonical_target_ordinary i s u enabled ru cu nu
  have both : t.color a = u.color a ∧ t.color b = u.color b := by
    have first := ordinary_split_label (s.color a) (s.color b) (t.color a) (t.color b) st
    have second := ordinary_split_label (s.color a) (s.color b) (u.color a) (u.color b) su
    rcases canonical_saddle_monomial i with left | right
    · have lt := canonical_target_color t ct (leftSource_mem word t.bits i) left
      have lu := canonical_target_color u cu (leftSource_mem word u.bits i) left
      exact ⟨lt.trans lu.symm,(first.1 lt).trans (second.1 lu).symm⟩
    · have rt := canonical_target_color t ct (rightSource_mem word t.bits i) right
      have ru := canonical_target_color u cu (rightSource_mem word u.bits i) right
      exact ⟨(first.2 rt).trans (second.2 ru).symm,rt.trans ru.symm⟩
  have same := rt.trans ru.symm
  apply State.ext_by_bits_color same
  funext x
  by_cases grid : x ∈ closedVertices n (rows word s.bits).length
  · by_cases outside : BraidFaceQuotient.outsideSaddle (closedEdges (rows word t.bits)) a b x
    · have passives := (UnreducedCube.passive_circles_of_edge s.bits i enabled).1 x
      have old := passives.mpr (by rw [← rt]; exact outside)
      exact (passive_color_eq i s t pt grid old).symm.trans (passive_color_eq i s u pu grid old)
    · by_cases left : ComponentGraph.Connected (closedEdges (rows word t.bits)) a x
      · have right : ComponentGraph.Connected (closedEdges (rows word u.bits)) a x := same ▸ left
        exact (t.colored left).symm.trans (both.1.trans (u.colored right))
      · have path : ComponentGraph.Connected (closedEdges (rows word t.bits)) b x :=
          Classical.byContradiction fun right => outside ⟨left,right⟩
        have other : ComponentGraph.Connected (closedEdges (rows word u.bits)) b x := same ▸ path
        exact (t.colored path).symm.trans (both.2.trans (u.colored other))
  · have off : x ∉ closedVertices n word.length := by simpa [rows] using grid
    exact (t.padding x off).trans (u.padding x off).symm

/-- Each source column meets at most one canonical-supported target.
The oriented smoothing forces the same crossing and one of the
two ordinary split labels, which determines the other label. -/
theorem integralSpecialization_canonical_target_unique (s t u : State word)
    (ct : canonicalVector word t ≠ 0) (cu : canonicalVector word u ≠ 0)
    (nt : integralSpecialization (fun v => if s == v then 1 else 0) t ≠ 0)
    (nu : integralSpecialization (fun v => if s == v then 1 else 0) u ≠ 0) : t = u := by
  obtain ⟨i,ei,ri,ti⟩ := integralSpecialization_basis_of_nonzero s t nt
  obtain ⟨j,ej,rj,uj⟩ := integralSpecialization_basis_of_nonzero s u nu
  have tb : t.bits = (canonical word).bits := Classical.byContradiction fun h => ct (canonicalVector_off h)
  have ub : u.bits = (canonical word).bits := Classical.byContradiction fun h => cu (canonicalVector_off h)
  have eq := raise_enabled_unique ⟨ei,ri⟩ ⟨ej,tb.trans (ub.symm.trans rj)⟩
  subst j
  exact canonical_targets_eq_of_saddle i s t u ei ri rj ct cu (ti ▸ nt) (uj ▸ nu)

/-- The entries of a fixed source into canonical-supported targets agree
whenever both are nonzero. -/
theorem integralSpecialization_same_on_canonical_targets (s t u : State word)
    (ct : canonicalVector word t ≠ 0) (cu : canonicalVector word u ≠ 0)
    (nt : integralSpecialization (fun v => if s == v then 1 else 0) t ≠ 0)
    (nu : integralSpecialization (fun v => if s == v then 1 else 0) u ≠ 0) :
    integralSpecialization (fun v => if s == v then 1 else 0) t =
      integralSpecialization (fun v => if s == v then 1 else 0) u :=
  congrArg (integralSpecialization (fun v => if s == v then 1 else 0))
    (integralSpecialization_canonical_target_unique s t u ct cu nt nu)

end Jones.Khovanov.IntegralIdempotents
