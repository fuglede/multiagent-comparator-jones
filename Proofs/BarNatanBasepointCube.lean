import Proofs.BarNatanBasepointTensor
import Proofs.BarNatanDegreePairing

/-! Basepoint change on the reduced filtered Bar–Natan braid cube. -/

namespace Jones.Khovanov.BarNatanBasepointCube

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents Linearization Pivot
open CutPermutation (Coloring)
open BarNatanBasepointTensor
open BarNatanConjugation (fiber mem_fiber fiber_nodup sum_fiber monomialComplex)

noncomputable section

variable {n : Nat} {w : BraidWord n}

abbrev Grid (w : BraidWord n) := {v : Vertex // v ∈ closedVertices n w.length}

def original (w : BraidWord n) : Grid w := ⟨mark, by simp [mark, mem_closedVertices]⟩

private abbrev circles (w : BraidWord n) (bits : Fin w.length → Bool) := closedComponents (rows w bits)

private theorem marked_circle (bits : Fin w.length → Bool) (x : Grid w) :
    ∃ c ∈ circles w bits, x.val ∈ c ∧ ∀ d ∈ circles w bits, x.val ∈ d → d = c :=
  closedComponents_unique_block _ (by simpa [rows] using x.property)

/-- The circle through the specified vertex in one cube resolution. -/
def circle (bits : Fin w.length → Bool) (x : Grid w) : List Vertex :=
  Classical.choose (marked_circle bits x)

theorem circle_mem (bits : Fin w.length → Bool) (x : Grid w) : circle bits x ∈ circles w bits :=
  (Classical.choose_spec (marked_circle bits x)).1

theorem circle_iff (bits : Fin w.length → Bool) (x : Grid w) (c : List Vertex) (inCs : c ∈ circles w bits) :
    x.val ∈ c ↔ c = circle bits x := by
  obtain ⟨_,member,only⟩ := Classical.choose_spec (marked_circle bits x)
  exact ⟨only c inCs, fun h => h ▸ member⟩

private theorem fiber_labels (bits : Fin w.length → Bool) :
    labelings (circles w bits) = labelingsAt (circle bits (original w)) (circles w bits) :=
  labelings_eq_at _ _ (fun c hc => circle_iff bits (original w) c hc)

private theorem original_valid (s : State w) :
    s.labels ∈ labelingsAt (circle s.bits (original w)) (circles w s.bits) :=
  fiber_labels s.bits ▸ s.valid

/-- Coefficients in a state with a different mark are indexed by the
original cube states using the idempotent relabeling on each fiber. -/
def relabeled (x : Grid w) (s : State w) : Labeling := moveMark (circle s.bits x) s.labels

theorem relabeled_valid (x : Grid w) (s : State w) :
    relabeled x s ∈ labelingsAt (circle s.bits x) (circles w s.bits) :=
  moveMark_mem _ _ (closedComponents_nodup _) (circle_mem _ _) ((mem_labelings_iff _ _).mp s.valid).1

@[simp] theorem relabeled_original (s : State w) : relabeled (original w) s = s.labels :=
  moveMark_same _ _ (closedComponents_nodup _) (circle_mem _ _) (original_valid s)

theorem relabeled_moveMark (x y : Grid w) (s : State w) :
    moveMark (circle s.bits y) (relabeled x s) = relabeled y s :=
  moveMark_compose _ _ _ (circle_mem _ _) (circle_mem _ _) ((mem_labelings_iff _ _).mp s.valid).1

private theorem vertexColor_lookup (bits : Fin w.length → Bool) (x : Grid w) {l : Labeling}
    (projection : l.map Prod.fst = circles w bits) :
    l.lookup (circle bits x) = some (vertexColor l x.val) := by
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (projection.symm ▸ circle_mem bits x)
  have onCircle : x.val ∈ p.1 :=
    (circle_iff bits x p.1 (projection ▸ List.mem_map_of_mem hp)).mpr eq
  rw [← eq, lookup_eq_of_mem (projection.symm ▸ closedComponents_nodup _) hp,
    vertexColor_of_circle_of_projection _ projection hp onCircle]

/-- Idempotent relabeling either fixes every on-grid color or complements
them all, according to the original color at the chosen vertex. -/
theorem relabeled_color (x y : Grid w) (s : State w) : vertexColor (relabeled x s) y.val =
    if s.color x.val then s.color y.val else !s.color y.val := by
  have projection := ((mem_labelings_iff _ _).mp s.valid).1
  have relabeledProjection := ((mem_labelingsAt_iff _ _ _).mp (relabeled_valid x s)).1
  have color := vertexColor_lookup s.bits y relabeledProjection
  have normalized : (relabeled x s).lookup (circle s.bits y) =
      some (if s.color x.val then s.color y.val else !s.color y.val) := by
    rw [relabeled, moveMark, lookup_recolor, vertexColor_lookup _ _ projection,
      vertexColor_lookup _ _ projection]
    rfl
  exact Option.some.inj (color.symm.trans normalized)

@[simp] theorem relabeled_marked (x : Grid w) (s : State w) : vertexColor (relabeled x s) x.val = true := by
  rw [relabeled_color]
  cases s.color x.val <;> rfl

theorem relabeled_colored (x : Grid w) (s : State w) :
    Coloring (closedEdges (rows w s.bits)) (vertexColor (relabeled x s)) := by
  intro u v path
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge h =>
    obtain ⟨hu,hv⟩ := closedEdges_endpoints h
    let xu : Grid w := ⟨_, by simpa [rows] using hu⟩
    let xv : Grid w := ⟨_, by simpa [rows] using hv⟩
    rw [relabeled_color x xu, relabeled_color x xv]
    have same : s.color xu.val = s.color xv.val := s.colored (.edge h)
    rw [same]

/-- The coordinate predicate of the diagonal differential is unchanged
by relabeling at the new mark. -/
theorem relabeled_free (x : Grid w) (s : State w) (i : Fin w.length) :
    BarNatanColoring.free w (vertexColor (relabeled x s)) i = BarNatanColoring.free w s.color i := by
  have before := ((BarNatanColoring.coloring_iff_rows w s.bits s.color).mp s.colored).2 i
  have after := ((BarNatanColoring.coloring_iff_rows w s.bits _).mp (relabeled_colored x s)).2 i
  let j := w[i.val].index
  have hRow := i.isLt
  have hIndex := j.isLt
  let left : Grid w := ⟨(i.val,j.val),mem_closedVertices.mpr ⟨by omega,by omega⟩⟩
  let right : Grid w := ⟨(i.val+1,j.val+1),mem_closedVertices.mpr ⟨by omega,by omega⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [BarNatanColoring.free_iff_all_equal _ _ _ after, BarNatanColoring.free_iff_all_equal _ _ _ before]
  rw [relabeled_color x left, relabeled_color x right]
  cases s.color x.val <;> simp [left, right, j]

theorem relabeled_setState_color (x y : Grid w) (s : State w) (i : Fin w.length) (value : Bool) :
    vertexColor (relabeled x (BarNatan.setState s i value)) y.val = vertexColor (relabeled x s) y.val := by
  rw [relabeled_color, relabeled_color, BarNatan.setState_color]

private theorem relabeled_injective_at (x : Grid w) {s t : State w} (same : s.bits = t.bits)
    (labels : relabeled x s = relabeled x t) : s = t := by
  have undo (u : State w) := moveMark_back _ _ _ (closedComponents_nodup (rows w u.bits))
    (circle_mem u.bits (original w)) (circle_mem u.bits x) (original_valid u)
  have he : s.labels = t.labels := by
    rw [← undo s, ← undo t]
    change moveMark (circle s.bits (original w)) (relabeled x s) =
      moveMark (circle t.bits (original w)) (relabeled x t)
    rw [same, labels]
  exact State.ext_by_bits_color same (congrArg vertexColor he)

private theorem sum_relabeled_fiber (x : Grid w) (bits : Fin w.length → Bool) (f : Labeling → Bool) :
    sum (fiber w bits) (fun s => f (relabeled x s)) = sum (labelingsAt (circle bits x) (circles w bits)) f := by
  calc
    _ = sum (fiber w bits) (fun s => f (moveMark (circle bits x) s.labels)) := by
      apply sum_congr
      intro s hs
      simp only [relabeled, mem_fiber.mp hs]
    _ = sum (labelings (circles w bits)) (fun l => f (moveMark (circle bits x) l)) :=
      sum_fiber bits (fun l => f (moveMark (circle bits x) l))
    _ = sum ((labelingsAt (circle bits (original w)) (circles w bits)).map (moveMark (circle bits x))) f := by
      rw [sum_map_eq, fiber_labels]
    _ = _ := sum_perm (moveMark_perm _ _ _ (closedComponents_nodup _) (circle_mem _ _) (circle_mem _ _)) f

private abbrev coeff := BarNatanBasisChange.coefficient

/-- The tensor change of basis at a chosen mark, in the common indexing. -/
def changeAt (x : Grid w) (v : Vector (State w)) (t : State w) : Bool :=
  sum (fiber w t.bits) (fun s => v s && coeff (relabeled x s) (relabeled x t))

@[simp] theorem changeAt_original (v : Vector (State w)) :
    changeAt (original w) v = BarNatanBasisChange.changeCube v := by
  rw [BarNatanConjugation.changeCube_eq_transform]
  funext t
  simp [changeAt, BarNatanConjugation.transform]

@[simp] theorem changeAt_zero (x : Grid w) : changeAt x zero = zero := by
  funext t
  simp [changeAt, zero]

theorem changeAt_add (x : Grid w) (u v : Vector (State w)) : changeAt x (add u v) = add (changeAt x u) (changeAt x v) := by
  funext t
  simp only [changeAt, add, Bool.and_xor_distrib_right, sum_xor]

private theorem square_coefficient (x : Grid w) {s t : State w} (bits : s.bits = t.bits) :
    (sum (fiber w t.bits) fun u => coeff (relabeled x s) (relabeled x u) &&
      coeff (relabeled x u) (relabeled x t)) = (t == s) := by
  rw [sum_relabeled_fiber x t.bits (fun l => coeff (relabeled x s) l && coeff l (relabeled x t))]
  have hs : relabeled x s ∈ labelingsAt (circle t.bits x) (circles w t.bits) := bits ▸ relabeled_valid x s
  have square : (sum (labelingsAt (circle t.bits x) (circles w t.bits)) fun l =>
      coeff (relabeled x s) l && coeff l (relabeled x t)) = (relabeled x s == relabeled x t) :=
    coefficient_squared_fixed _ _ hs (relabeled_valid x t)
  rw [square]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => (relabeled_injective_at x bits h).symm,fun h => congrArg (relabeled x) h.symm⟩

private def sandwich (a b : Grid w) (s t : State w) : Bool :=
  sum (fiber w t.bits) fun m => coeff (relabeled a s) (relabeled a m) && coeff (relabeled b m) (relabeled b t)

/-- Coordinates of the same idempotent cochain in the two monomial bases. -/
def rebase (a b : Grid w) (v : Vector (State w)) : Vector (State w) := changeAt b (changeAt a v)

private theorem rebase_sum (a b : Grid w) (v : Vector (State w)) (t : State w) :
    rebase a b v t = sum (fiber w t.bits) (fun s => v s && sandwich a b s t) := by
  calc
    _ = sum (fiber w t.bits) (fun m => sum (fiber w t.bits) (fun s =>
        (v s && coeff (relabeled a s) (relabeled a m)) && coeff (relabeled b m) (relabeled b t))) := by
      unfold rebase changeAt
      apply sum_congr
      intro m hm
      rw [← sum_and_right, mem_fiber.mp hm]
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro s _
      rw [sandwich, ← sum_and_left]
      apply sum_congr
      intro m _
      simp only [Bool.and_assoc]

@[simp] theorem changeAt_involutive (a : Grid w) (v : Vector (State w)) : changeAt a (changeAt a v) = v := by
  funext t
  change rebase a a v t = v t
  rw [rebase_sum, ← sum_delta _ (fiber_nodup t.bits) t (mem_fiber.mpr rfl) v]
  apply sum_congr
  intro s hs
  rw [sandwich, square_coefficient a (mem_fiber.mp hs), Bool.and_comm]

/-- Quantum degree with the circle through `x` omitted. -/
def quantumDegreeAt (x : Grid w) (s : State w) : Int :=
  quantumShift w s.height + degreeAt (circle s.bits x) (relabeled x s)

@[simp] theorem quantumDegreeAt_original (s : State w) : quantumDegreeAt (original w) s = s.bidegree.2 := by
  rw [quantumDegreeAt, relabeled_original]
  change _ = quantumShift w s.height + labelDegree s.labels
  rw [labelDegree_eq_at _ _ ((mem_labelings_iff _ _).mp s.valid).1
    (fun c hc => circle_iff s.bits (original w) c hc)]

private theorem sandwich_matrix (a b : Grid w) (s t : State w) :
    sandwich a b s t = sum (labelingsAt (circle t.bits a) (circles w t.bits))
      (fun l => coeff (relabeled a s) l && coeff (moveMark (circle t.bits b) l) (relabeled b t)) := by
  unfold sandwich
  rw [← sum_relabeled_fiber a t.bits (fun l =>
    coeff (relabeled a s) l && coeff (moveMark (circle t.bits b) l) (relabeled b t))]
  apply sum_congr
  intro m hm
  rw [← mem_fiber.mp hm, relabeled_moveMark]

private theorem sandwich_degree (a b : Grid w) {s t : State w} (bits : s.bits = t.bits)
    (nonzero : sandwich a b s t = true) : quantumDegreeAt a s ≤ quantumDegreeAt b t := by
  by_cases same : circle t.bits a = circle t.bits b
  · have rightLabels (m : State w) (hm : m.bits = t.bits) : relabeled b m = relabeled a m := by
      simp only [relabeled, hm, same]
    have he : sandwich a b s t = sandwich a a s t := by
      unfold sandwich
      apply sum_congr
      intro m hm
      rw [rightLabels m (mem_fiber.mp hm), rightLabels t rfl]
    rw [he, sandwich, square_coefficient a bits, beq_iff_eq] at nonzero
    subst s
    simp only [quantumDegreeAt, rightLabels t rfl, same, Int.le_refl]
  · have hS : relabeled a s ∈ labelingsAt (circle t.bits a) (circles w t.bits) := bits ▸ relabeled_valid a s
    have hT := relabeled_valid b t
    have verify : rebaseCoefficient (circle t.bits a) (circle t.bits b) (circles w t.bits)
        (relabeled a s) (relabeled b t) = true := by
      rw [rebaseCoefficient_matrix _ _ same _ (closedComponents_nodup _) (circle_mem _ _), ← sandwich_matrix]
      exact nonzero
    obtain ⟨sCircles,sMarked⟩ := (mem_labelingsAt_iff _ _ _).mp hS
    obtain ⟨tCircles,tMarked⟩ := (mem_labelingsAt_iff _ _ _).mp hT
    have degree := rebaseCoefficient_filtration _ _ same _ (closedComponents_nodup _) (circle_mem _ _)
      (circle_mem _ _) sCircles tCircles sMarked tMarked verify
    unfold quantumDegreeAt
    have height : s.height = t.height := congrArg codeHeight bits
    rw [height, bits]
    exact Int.add_le_add_left degree _

/-- Moving between two marked vertices preserves every quantum filtration step. -/
theorem rebase_filtered (a b : Grid w) {q : Int} {v : Vector (State w)}
    (support : Above (quantumDegreeAt a) q v) : Above (quantumDegreeAt b) q (rebase a b v) := by
  intro t below
  rw [rebase_sum, ← sum_false (fiber w t.bits)]
  apply sum_congr
  intro s hm
  cases h : sandwich a b s t with
  | false => simp
  | true =>
    have deg := sandwich_degree a b (mem_fiber.mp hm) h
    rw [support s (by omega)]
    rfl

@[simp] theorem rebase_back (a b : Grid w) (v : Vector (State w)) : rebase b a (rebase a b v) = v := by
  simp [rebase]

/-- The reduced differential in the monomial basis at the chosen vertex. -/
def complexAt (x : Grid w) : Complex (State w) where
  d v := changeAt x (BarNatan.differential (changeAt x v))
  map_zero := by
    change changeAt x ((BarNatan.complex w).d (changeAt x zero)) = zero
    simp
  map_add u v := by
    change changeAt x ((BarNatan.complex w).d (changeAt x (add u v))) =
      add (changeAt x ((BarNatan.complex w).d (changeAt x u))) (changeAt x ((BarNatan.complex w).d (changeAt x v)))
    simp [changeAt_add]
  square_zero v := by simp [BarNatan.differential_square]

@[simp] theorem complexAt_original_d (v : Vector (State w)) :
    (complexAt (original w)).d v = (monomialComplex w).d v := by
  simp only [complexAt, changeAt_original]
  exact BarNatanConjugation.conjugates_differential v

/-- The marked complexes are isomorphic by the filtered map in both directions. -/
theorem rebase_chain (a b : Grid w) (v : Vector (State w)) :
    rebase a b ((complexAt a).d v) = (complexAt b).d (rebase a b v) := by
  simp [rebase, complexAt]

theorem complexAt_filtered (a : Grid w) {q : Int} {v : Vector (State w)}
    (support : Above (quantumDegreeAt a) q v) : Above (quantumDegreeAt a) q ((complexAt a).d v) := by
  have atOriginal := rebase_filtered a (original w) support
  have support' : BarNatanConjugation.quantumFiltered q (rebase a (original w) v) := by
    simpa only [Above, BarNatanConjugation.quantumFiltered, quantumDegreeAt_original] using atOriginal
  have originalSupport := BarNatanConjugation.monomial_filtered support'
  have moved : Above (quantumDegreeAt (original w)) q ((complexAt (original w)).d (rebase a (original w) v)) := by
    simpa only [Above, BarNatanConjugation.quantumFiltered, quantumDegreeAt_original, complexAt_original_d] using originalSupport
  rw [← rebase_chain] at moved
  simpa only [rebase_back] using rebase_filtered (original w) a moved

open BarNatanConjugation (monomialCoefficient monomialClass monomialCoefficient_class monomialClass_coefficient)

/-- A cycle at the chosen mark with nonzero coefficient at the isolated
idempotent knot generator and with quantum degree at least `q`. -/
def canonicalAboveAt (b : Braid) (x : Grid b.word) (q : Int) : Prop :=
  ∃ v : Vector (State b.word), Above (quantumDegreeAt x) q v ∧ (complexAt x).d v = zero ∧
    changeAt x v (BarNatanColoring.canonical b.word) = true

private theorem canonicalAboveAt_transfer (b : Braid) (a c : Grid b.word) (q : Int)
    (above : canonicalAboveAt b a q) : canonicalAboveAt b c q := by
  obtain ⟨v,support,cycle,canonical⟩ := above
  refine ⟨rebase a c v,rebase_filtered a c support,?_,?_⟩
  · rw [← rebase_chain, cycle]
    simp [rebase]
  · simpa only [rebase, changeAt_involutive] using canonical

private theorem canonicalAboveAt_original (b : Braid) (knot : IsKnot b) (q : Int) :
    canonicalAboveAt b (original b.word) q ↔ Reduction.canonicalClassAbove b q := by
  constructor
  · rintro ⟨v,support,cycle,h⟩
    let c : (monomialComplex b.word).Cycle := ⟨v,by simpa only [complexAt_original_d] using cycle⟩
    have hc : monomialCoefficient b (Quotient.mk _ c) = true := by
      change BarNatanBasisChange.changeCube v (BarNatanColoring.canonical b.word) = true
      simpa only [changeAt_original] using h
    refine ⟨c,?_,?_⟩
    · simpa only [Above, quantumDegreeAt_original] using support
    · exact (monomialClass_coefficient b knot (Quotient.mk _ c)).symm.trans
        (congrArg (monomialClass b) hc)
  · rintro ⟨c,support,h⟩
    refine ⟨c.val,?_,?_,?_⟩
    · simpa only [Above, quantumDegreeAt_original] using support
    · simpa only [complexAt_original_d] using c.property
    · rw [changeAt_original]
      change monomialCoefficient b (Quotient.mk _ c) = true
      rw [h, monomialCoefficient_class]

/-- The canonical knot filtration threshold is independent of the vertex
chosen for reduction. -/
theorem canonical_basepoint (b : Braid) (knot : IsKnot b) (x : Grid b.word) (q : Int) :
    canonicalAboveAt b x q ↔ Reduction.canonicalClassAbove b q :=
  ⟨fun h => (canonicalAboveAt_original b knot q).mp (canonicalAboveAt_transfer b x _ q h),
    fun h => canonicalAboveAt_transfer b _ x q ((canonicalAboveAt_original b knot q).mpr h)⟩

end

end Jones.Khovanov.BarNatanBasepointCube
