import Proofs.BarNatanCubeBasis

/-!
# Pointwise interpretation of the Bar–Natan basis change

A tensor coefficient is nonzero exactly when each circle coefficient
is nonzero. On valid resolutions this can be read at every vertex, so
the comparison does not depend on the ordering of the circles.
-/

namespace Jones.Khovanov.BarNatanBasisChange

open ComponentGraph ResolutionComponents ChainBasis BarNatanLocalAlgebra

private theorem coefficient_readColor_iff (cs : Components) (s t : Vertex → Bool) :
    coefficient (readColor cs s) (readColor cs t) = true ↔
      ∀ c ∈ cs, changeBasis (s (c.headD mark)) (t (c.headD mark)) = true := by
  induction cs with
  | nil => simp [readColor, coefficient]
  | cons c cs ih =>
    simp only [readColor, List.map_cons, coefficient, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, List.forall_mem_cons]
    exact and_congr_right (fun _ => ih)

/-- Nonzero coefficients can be tested using any representative of each
circle, or equivalently using all vertices of the grid. -/
theorem coefficient_iff_pointwise (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows)) :
    coefficient s t = true ↔ ∀ x, changeBasis (vertexColor s x) (vertexColor t x) = true := by
  have hr := coefficient_readColor_iff (closedComponents rows) (vertexColor s) (vertexColor t)
  rw [readColor_vertexColor rows hs, readColor_vertexColor rows ht] at hr
  rw [hr]
  constructor
  · intro test x
    by_cases grid : x ∈ closedVertices n rows.length
    · obtain ⟨c, hc, hx, _⟩ := closedComponents_unique_block rows grid
      have path := (closedComponents_connected rows grid).mp
        ⟨c, hc, hx, ResolutionLabelDegree.block_head_mem (closedComponents_nonempty hc)⟩
      rw [vertexColor_constant rows hs path, vertexColor_constant rows ht path]
      exact test c hc
    · rw [vertexColor_outside rows hs grid, vertexColor_outside rows ht grid]
      rfl
  · exact fun test c _ => test (c.headD mark)

end Jones.Khovanov.BarNatanBasisChange
