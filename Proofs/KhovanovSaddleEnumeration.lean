import Proofs.KhovanovChainBasis
import Proofs.ResolutionLabeling

namespace Jones.Khovanov.SaddleEnumeration

open ComponentGraph ResolutionComponents ChainBasis BraidFaceQuotient
open FourTailFaces SmoothingOrientation CutPermutation

/-- Connectivity test on the circles already computed by the closure fold. -/
def sameCircle (rows : ResolvedRows n) : Vertex → Vertex → Bool :=
  let circles := closedComponents rows
  fun x y => circles.any fun c => c.contains x && c.contains y

theorem sameCircle_iff_connected (rows : ResolvedRows n) {x y : Vertex}
    (hx : x ∈ closedVertices n rows.length) :
    sameCircle rows x y = true ↔ Connected (closedEdges rows) x y := by
  rw [← closedComponents_connected rows hx]
  simp [sameCircle, Together, List.any_eq_true]

/-- Apply a local coefficient rule, keeping the labels of unaffected circles. -/
def allowedWith (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (rows : ResolvedRows n) (u v : Vertex)
    (input : Vertex → Bool) : (Vertex → Bool) → Bool :=
  let same := sameCircle rows
  let split := same u v
  let left := input u
  let right := input v
  let vertices := closedVertices n rows.length
  fun output =>
    rule split left right (output u) (output v) &&
      vertices.all (fun x => same u x || same v x || (input x == output x))

/-- The nonzero saddle test for the ordinary Frobenius coefficient. -/
def allowed (rows : ResolvedRows n) (u v : Vertex) (input : Vertex → Bool) : (Vertex → Bool) → Bool :=
  allowedWith saddleRule rows u v input

theorem allowedWith_iff (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (rows : ResolvedRows n) {u v : Vertex}
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length)
    {input output : Vertex → Bool}
    (offGrid : ∀ x ∉ closedVertices n rows.length, input x = output x) :
    allowedWith rule rows u v input output = true ↔
      (∀ x, outsideSaddle (closedEdges rows) u v x → input x = output x) ∧
      rule (sameCircle rows u v) (input u) (input v) (output u) (output v) = true := by
  classical
  unfold allowedWith outsideSaddle
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨step, keep⟩
    refine ⟨?_, step⟩
    intro x h
    by_cases hx : x ∈ closedVertices n rows.length
    · have hlabel := keep x hx
      simp only [Bool.or_eq_true, sameCircle_iff_connected rows hu, sameCircle_iff_connected rows hv,
        h.1, h.2, false_or, beq_iff_eq] at hlabel
      exact hlabel
    · exact offGrid x hx
  · rintro ⟨keep, step⟩
    refine ⟨step, ?_⟩
    intro x hx
    by_cases h₁ : Connected (closedEdges rows) u x
    · simp [Bool.or_eq_true, sameCircle_iff_connected rows hu, h₁]
    · by_cases h₂ : Connected (closedEdges rows) v x
      · simp [Bool.or_eq_true, sameCircle_iff_connected rows hv, h₂]
      · simp [keep x ⟨h₁, h₂⟩]

theorem allowed_iff (rows : ResolvedRows n) {u v : Vertex}
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length)
    {input output : Vertex → Bool}
    (offGrid : ∀ x ∉ closedVertices n rows.length, input x = output x) :
    allowed rows u v input output = true ↔
      SaddleAllowed (closedEdges rows) u v input output := by
  classical
  have splitTest : sameCircle rows u v = decide (Connected (closedEdges rows) u v) := by
    apply Bool.eq_iff_iff.mpr
    rw [sameCircle_iff_connected rows hu]
    simp
  rw [allowed, allowedWith_iff saddleRule rows hu hv offGrid, splitTest]
  rfl

/-- Enumerate exactly those enhanced target resolutions that pass the saddle test. -/
def edgeLabels (rows next : ResolvedRows n) (u v : Vertex) (input : Vertex → Bool) :
    List Labeling :=
  let test := allowed rows u v input
  (labelings (closedComponents next)).filter fun l => test (vertexColor l)

def edgeColors (rows next : ResolvedRows n) (u v : Vertex) (input : Vertex → Bool) :
    List (Vertex → Bool) :=
  (edgeLabels rows next u v input).map vertexColor

theorem edgeColors_nodup (rows next : ResolvedRows n) (u v : Vertex) (input : Vertex → Bool) :
    (edgeColors rows next u v input).Nodup := by
  apply List.pairwise_map.mpr
  have hn : (edgeLabels rows next u v input).Nodup := (labelings_nodup _).filter _
  refine List.Pairwise.imp_of_mem ?_ hn
  intro l m hl hm hne heq
  have hL := (List.mem_filter.mp hl).1
  have hM := (List.mem_filter.mp hm).1
  exact hne ((readColor_vertexColor next hL).symm.trans <|
    (congrArg (readColor (closedComponents next)) heq).trans (readColor_vertexColor next hM))

/-- The finite list implements the saddle relation on padded marked colorings. -/
theorem mem_edgeColors_iff (rows next : ResolvedRows n) {u v : Vertex}
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length)
    (len : next.length = rows.length) {input output : Vertex → Bool}
    (padding : ∀ x ∉ closedVertices n rows.length, input x = false) :
    output ∈ edgeColors rows next u v input ↔
      Coloring (closedEdges next) output ∧ output mark = true ∧
        SaddleAllowed (closedEdges rows) u v input output := by
  constructor
  · intro hm
    obtain ⟨l, hl, rfl⟩ := (List.mem_map (f := vertexColor)).mp hm
    obtain ⟨hb, ha⟩ := List.mem_filter.mp hl
    have pad : ∀ x ∉ closedVertices n rows.length, input x = vertexColor l x := by
      intro x hx
      rw [padding x hx, vertexColor_outside next hb (by simpa only [len])]
    exact ⟨fun ⦃_ _⦄ path => vertexColor_constant next hb path,
      vertexColor_mark next hb, (allowed_iff rows hu hv pad).mp ha⟩
  · rintro ⟨constant, marked, step⟩
    have padOut (x : Vertex) (hx : x ∉ closedVertices n next.length) : output x = false := by
      rw [len] at hx
      have separate {a : Vertex} (ha : a ∈ closedVertices n rows.length) :
          ¬ Connected (closedEdges rows) a x := by
        intro path
        obtain ⟨c, hc, _, hxc⟩ := (closedComponents_connected rows ha).mpr path
        exact hx ((closedComponents_flatten_perm rows).mem_iff.mp
          (List.mem_flatten.mpr ⟨c, hc, hxc⟩))
      exact (step.1 x ⟨separate hu, separate hv⟩).symm.trans (padding x hx)
    have pad : ∀ x ∉ closedVertices n rows.length, input x = output x := by
      intro x hx
      exact (padding x hx).trans (padOut x (by simpa only [len])).symm
    have hConstant : ∀ {x y}, Connected (closedEdges next) x y → output x = output y :=
      fun path => constant path
    let l := readColor (closedComponents next) output
    have he := vertexColor_readColor next hConstant marked padOut
    refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨readColor_mem next hConstant marked, ?_⟩, he⟩
    change allowed rows u v input (vertexColor l) = true
    rw [he]
    exact (allowed_iff rows hu hv pad).mpr step

/-- The finite predicate gives the same eligible marked colorings as the
reference saddle relation, with each coloring appearing once. -/
theorem edgeColors_perm_markedSaddleImages (rows next : ResolvedRows n) {u v : Vertex}
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length)
    (len : next.length = rows.length) {input : Vertex → Bool}
    (padding : ∀ x ∉ closedVertices n rows.length, input x = false) :
    (edgeColors rows next u v input).Perm
      ((ResolutionLabeling.saddleImages rows next u v input).filter (· mark)) := by
  have hn : ((ResolutionLabeling.saddleImages rows next u v input).filter (· mark)).Nodup :=
    (ResolutionLabeling.saddleImages_nodup _ _ _ _ _).filter _
  apply (List.perm_ext_iff_of_nodup (edgeColors_nodup _ _ _ _ _) hn).mpr
  intro output
  rw [mem_edgeColors_iff rows next hu hv len padding, List.mem_filter,
    ResolutionLabeling.mem_saddleImages rows next u v len hu hv input output]
  exact ⟨fun ⟨colored, marked, step⟩ => ⟨⟨colored, step⟩, marked⟩,
    fun ⟨⟨colored, step⟩, marked⟩ => ⟨colored, marked, step⟩⟩

end Jones.Khovanov.SaddleEnumeration
