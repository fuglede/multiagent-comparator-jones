import Proofs.BarNatanSaddleColorings
import Proofs.BarNatanConcreteSaddles

/-!
# The reduced local intertwining identity at a saddle

The two labels describe the cut components. On the joined side both
entries encode the same label. The marked label is fixed to X wherever
the marked vertex lies on the cut.
-/

namespace Jones.Khovanov.BarNatanLocalAlgebra

open ResolutionLabelDegree.Bridge BarNatanConcreteSaddles Linearization

def pairFits (joined markLeft markRight : Bool) (p : Bool × Bool) : Bool :=
  (!joined || p.1 == p.2) && (!markLeft || p.1) && (!markRight || p.2)

def pairChange (s t : Bool × Bool) : Bool :=
  changeBasis s.1 t.1 && changeBasis s.2 t.2

def pairSaddle (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (split : Bool) (s t : Bool × Bool) : Bool := rule split s.1 s.2 t.1 t.2

/-- Changing basis after the ordinary-basis deformation agrees with
changing basis first and applying the diagonal rule. -/
theorem pair_intertwining (split markLeft markRight : Bool) (s t : Bool × Bool)
    (source : pairFits split markLeft markRight s = true)
    (target : pairFits (!split) markLeft markRight t = true) :
    (sum sourcePairs fun m => pairFits (!split) markLeft markRight m &&
      pairSaddle deformedRule split s m && pairChange m t) =
    (sum sourcePairs fun m => pairFits split markLeft markRight m &&
      pairChange s m && pairSaddle idempotentRule split m t) := by
  obtain ⟨a,c⟩ := s
  obtain ⟨u,v⟩ := t
  cases split <;> cases markLeft <;> cases markRight <;>
    cases a <;> cases c <;> cases u <;> cases v <;>
    first | contradiction | rfl

end Jones.Khovanov.BarNatanLocalAlgebra

namespace Jones.Khovanov.BarNatanBasisChange

open ComponentGraph ResolutionComponents ChainBasis CutPermutation ResolutionLabelDegree
open BarNatanLocalAlgebra BarNatanConcreteSaddles Linearization

variable {n : Nat}

private def labelsAt (b : Bridge) (color : Vertex → Bool) : Bool × Bool :=
  (color b.a, color b.b)

/-- A geometric saddle rule with the colors away from the cut preserved. -/
noncomputable def saddleWeight (b : Bridge) (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (split : Bool) (input output : Vertex → Bool) : Bool := by
  classical
  exact decide (∀ x, ¬b.Affected x → input x = output x) &&
    pairSaddle rule split (labelsAt b input) (labelsAt b output)

private theorem pairFits_eq_decide (b : Bridge) (joined : Bool) (p : Bool × Bool) :
    letI := Classical.propDecidable
    pairFits joined (decide (Connected b.edges b.a mark)) (decide (Connected b.edges b.b mark)) p =
      decide (b.localCompatible joined p.1 p.2) := by
  classical
  apply Bool.eq_iff_iff.mpr
  obtain ⟨a,c⟩ := p
  cases joined <;> cases a <;> cases c <;> simp [pairFits, Bridge.localCompatible]

private theorem coefficient_eq (b : Bridge) (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows))
    (cs : Coloring b.edges (vertexColor s)) (ct : Coloring b.edges (vertexColor t)) :
    letI := Classical.propDecidable
    coefficient s t = (decide (∀ x, ¬b.Affected x →
      changeBasis (vertexColor s x) (vertexColor t x) = true) &&
      pairChange (labelsAt b (vertexColor s)) (labelsAt b (vertexColor t))) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_iff_pointwise rows hs ht, b.change_iff cs ct]
  simp only [pairChange, labelsAt, Bool.and_eq_true, decide_eq_true_eq]

private theorem color_cut (b : Bridge) (rows : ResolvedRows n) (joined : Bool)
    (paths : ∀ x y, Connected (closedEdges rows) x y ↔ Connected (b.sideEdges joined) x y)
    {l : Labeling} (valid : l ∈ labelings (closedComponents rows)) :
    Coloring b.edges (vertexColor l) := by
  intro x y he
  exact vertexColor_constant rows valid ((paths x y).mpr (b.lift_to_side joined he))

private theorem compatible_at (b : Bridge) (rows : ResolvedRows n) (joined : Bool)
    (paths : ∀ x y, Connected (closedEdges rows) x y ↔ Connected (b.sideEdges joined) x y)
    {l : Labeling} (valid : l ∈ labelings (closedComponents rows)) :
    b.localCompatible joined (vertexColor l b.a) (vertexColor l b.b) := by
  have onCut := color_cut b rows joined paths valid
  refine ⟨?_, fun h => (onCut h).trans (vertexColor_mark rows valid),
    fun h => (onCut h).trans (vertexColor_mark rows valid)⟩
  intro h
  apply vertexColor_constant rows valid
  exact (paths _ _).mpr (by simpa [Bridge.sideEdges, h] using b.connected_join)

/-- An edge intertwines the resolution-wise tensor matrices. The two
finite sums run over the actual reduced labelings of the target and
source smoothing, respectively. -/
theorem saddle_intertwining (b : Bridge) (old next : ResolvedRows n) (split : Bool)
    (oldGrid : b.vertices = closedVertices n old.length)
    (nextGrid : b.vertices = closedVertices n next.length)
    (oldPaths : ∀ x y, Connected (closedEdges old) x y ↔ Connected (b.sideEdges split) x y)
    (nextPaths : ∀ x y, Connected (closedEdges next) x y ↔ Connected (b.sideEdges (!split)) x y)
    {s t : Labeling} (hs : s ∈ labelings (closedComponents old)) (ht : t ∈ labelings (closedComponents next)) :
    (sum (labelings (closedComponents next)) fun m =>
      saddleWeight b deformedRule split (vertexColor s) (vertexColor m) && coefficient m t) =
    (sum (labelings (closedComponents old)) fun m =>
      coefficient s m && saddleWeight b idempotentRule split (vertexColor m) (vertexColor t)) := by
  classical
  let input := vertexColor s
  let output := vertexColor t
  let start := labelsAt b input
  let finish := labelsAt b output
  let leftMark := decide (Connected b.edges b.a mark)
  let rightMark := decide (Connected b.edges b.b mark)
  let away := decide (∀ x, ¬b.Affected x → changeBasis (input x) (output x) = true)
  have cs := color_cut b old split oldPaths hs
  have ct := color_cut b next (!split) nextPaths ht
  have ms := vertexColor_mark old hs
  have mt := vertexColor_mark next ht
  have padS (x : Vertex) (hx : x ∉ b.vertices) : input x = false :=
    vertexColor_outside old hs (by rwa [← oldGrid])
  have padT (x : Vertex) (hx : x ∉ b.vertices) : output x = false :=
    vertexColor_outside next ht (by rwa [← nextGrid])
  have startFits : pairFits split leftMark rightMark start = true := by
    rw [pairFits_eq_decide]
    exact decide_eq_true (compatible_at b old split oldPaths hs)
  have finishFits : pairFits (!split) leftMark rightMark finish = true := by
    rw [pairFits_eq_decide]
    exact decide_eq_true (compatible_at b next (!split) nextPaths ht)
  let f (m : Labeling) := saddleWeight b deformedRule split input (vertexColor m) && coefficient m t
  let g (m : Labeling) := coefficient s m && saddleWeight b idempotentRule split (vertexColor m) output
  have leftZero (m : Labeling) (_ : m ∈ labelings (closedComponents next)) :
      (∀ x, ¬b.Affected x → vertexColor m x = input x) ∨ f m = false := by
    by_cases h : ∀ x, ¬b.Affected x → input x = vertexColor m x
    · exact .inl (fun x hx => (h x hx).symm)
    · exact .inr (by simp only [f, saddleWeight, decide_eq_false h, Bool.false_and])
  have rightZero (m : Labeling) (_ : m ∈ labelings (closedComponents old)) :
      (∀ x, ¬b.Affected x → vertexColor m x = output x) ∨ g m = false := by
    by_cases h : ∀ x, ¬b.Affected x → vertexColor m x = output x
    · exact .inl h
    · exact .inr (by simp only [g, saddleWeight, decide_eq_false h, Bool.false_and, Bool.and_false])
  have leftSum := b.sum_labelings_eq_sourcePairs next (!split) nextGrid nextPaths cs ms padS f leftZero
  have rightSum := b.sum_labelings_eq_sourcePairs old split oldGrid oldPaths ct mt padT g rightZero
  change sum (labelings (closedComponents next)) f = sum (labelings (closedComponents old)) g
  rw [leftSum, rightSum]
  have leftTerm (p : Bool × Bool) :
      (decide (b.localCompatible (!split) p.1 p.2) &&
        f (readColor (closedComponents next) (b.recolor input p.1 p.2))) =
      (away && (pairFits (!split) leftMark rightMark p &&
        pairSaddle deformedRule split start p && pairChange p finish)) := by
    rw [pairFits_eq_decide]
    by_cases hp : b.localCompatible (!split) p.1 p.2
    · let m := b.recolor input p.1 p.2
      have valid := b.recolor_in_basis next (!split) nextPaths cs ms hp
      have color := b.vertexColor_recolor next (!split) nextGrid nextPaths cs ms padS hp
      have keep : ∀ x, ¬b.Affected x → input x = m x := fun x hx => (b.recolor_outside hx).symm
      have away' : (∀ x, ¬b.Affected x → changeBasis (m x) (output x) = true) ↔
          (∀ x, ¬b.Affected x → changeBasis (input x) (output x) = true) := by
        constructor <;> intro h x hx <;> simpa only [keep x hx] using h x hx
      have atP : labelsAt b m = p := Prod.ext (by simp [labelsAt, m]) (by simp [labelsAt, m])
      simp only [decide_eq_true hp, Bool.true_and, f]
      rw [coefficient_eq b next valid ht (color_cut b next (!split) nextPaths valid) ct]
      change (saddleWeight b deformedRule split input (vertexColor (readColor (closedComponents next) m)) &&
        (decide (∀ x, ¬b.Affected x → changeBasis (vertexColor (readColor (closedComponents next) m) x) (output x) = true) &&
          pairChange (labelsAt b (vertexColor (readColor (closedComponents next) m))) finish)) = _
      rw [show vertexColor (readColor (closedComponents next) m) = m from color,
        saddleWeight, decide_eq_true keep, Bool.true_and, atP]
      have awayBool : decide (∀ x, ¬b.Affected x → changeBasis (m x) (output x) = true) = away := by
        apply Bool.eq_iff_iff.mpr
        simp only [away, decide_eq_true_eq]
        exact away'
      rw [awayBool, Bool.and_left_comm]
    · simp [hp]
  have rightTerm (p : Bool × Bool) :
      (decide (b.localCompatible split p.1 p.2) &&
        g (readColor (closedComponents old) (b.recolor output p.1 p.2))) =
      (away && (pairFits split leftMark rightMark p &&
        pairChange start p && pairSaddle idempotentRule split p finish)) := by
    rw [pairFits_eq_decide]
    by_cases hp : b.localCompatible split p.1 p.2
    · let m := b.recolor output p.1 p.2
      have valid := b.recolor_in_basis old split oldPaths ct mt hp
      have color := b.vertexColor_recolor old split oldGrid oldPaths ct mt padT hp
      have keep : ∀ x, ¬b.Affected x → m x = output x := fun _ hx => b.recolor_outside hx
      have away' : (∀ x, ¬b.Affected x → changeBasis (input x) (m x) = true) ↔
          (∀ x, ¬b.Affected x → changeBasis (input x) (output x) = true) := by
        constructor <;> intro h x hx <;> simpa only [keep x hx] using h x hx
      have atP : labelsAt b m = p := Prod.ext (by simp [labelsAt, m]) (by simp [labelsAt, m])
      simp only [decide_eq_true hp, Bool.true_and, g]
      rw [coefficient_eq b old hs valid cs (color_cut b old split oldPaths valid)]
      change ((decide (∀ x, ¬b.Affected x → changeBasis (input x) (vertexColor (readColor (closedComponents old) m) x) = true) &&
        pairChange start (labelsAt b (vertexColor (readColor (closedComponents old) m)))) &&
        saddleWeight b idempotentRule split (vertexColor (readColor (closedComponents old) m)) output) = _
      rw [show vertexColor (readColor (closedComponents old) m) = m from color,
        saddleWeight, decide_eq_true keep, Bool.true_and, atP]
      have awayBool : decide (∀ x, ¬b.Affected x → changeBasis (input x) (m x) = true) = away := by
        apply Bool.eq_iff_iff.mpr
        simp only [away, decide_eq_true_eq]
        exact away'
      rw [awayBool, Bool.and_assoc]
    · simp [hp]
  rw [sum_congr (fun p _ => leftTerm p), sum_congr (fun p _ => rightTerm p), sum_and_left, sum_and_left,
    pair_intertwining split leftMark rightMark start finish startFits finishFits]

end Jones.Khovanov.BarNatanBasisChange
