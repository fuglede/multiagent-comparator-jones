import Proofs.KhovanovChainBasis
import Proofs.BraidFaceDifferential

namespace Jones.Khovanov.SaddleEnumeration

open ComponentGraph ResolutionComponents ChainBasis BraidFaceQuotient
open FourTailFaces SmoothingOrientation CutPermutation

/-- Connectivity test on the circles already computed by the closure fold. -/
def sameCircle (rows : ResolvedRows n) (x y : Vertex) : Bool :=
  (closedComponents rows).any fun c => c.contains x && c.contains y

theorem sameCircle_iff_connected (rows : ResolvedRows n) {x y : Vertex}
    (hx : x ∈ closedVertices n rows.length) :
    sameCircle rows x y = true ↔ Connected (closedEdges rows) x y := by
  rw [← closedComponents_connected rows hx]
  simp [sameCircle, Together, List.any_eq_true]

/-- The nonzero saddle test, with unchanged labels checked over the finite grid. -/
def allowed (rows : ResolvedRows n) (u v : Vertex)
    (input output : Vertex → Bool) : Bool :=
  saddleRule (sameCircle rows u v) (input u) (input v) (output u) (output v) &&
    (closedVertices n rows.length).all (fun x =>
      sameCircle rows u x || sameCircle rows v x || (input x == output x))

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
  unfold allowed SaddleAllowed saddleCoefficient outsideSaddle
  rw [splitTest, Bool.and_eq_true, List.all_eq_true]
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

/-- Enumerate exactly those enhanced target resolutions that pass the saddle test. -/
def edgeLabels (rows next : ResolvedRows n) (u v : Vertex) (input : Vertex → Bool) :
    List Labeling :=
  (labelings (closedComponents next)).filter fun l => allowed rows u v input (vertexColor l)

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

namespace Face

variable (face : Face n)

private theorem rowLength (corner : Face.Corner) :
    (face.rowsAt corner).length = face.rows.length := by
  cases corner <;> simp [Face.rowsAt, Face.firstCorner, Face.secondCorner, Face.finalCorner]

private theorem portMem (corner : Face.Corner) (p : Port) :
    face.tailVertex p ∈ closedVertices n ((face.rowsAt corner).map toRouting).length := by
  rw [List.length_map, rowLength face]
  exact mem_closedVertices.mpr (face.tailVertex_in_grid p)

/-- The executable target enumeration agrees with the reduced face lists. -/
theorem edgeColors_perm_reducedStepImages (corner next : Face.Corner) (s : Saddle)
    (perm : face.permutationAt next = switch (face.permutationAt corner) s)
    {input : Vertex → Bool} (colored : Coloring (face.graph corner) input) (marked : input mark = true)
    (padding : ∀ x ∉ closedVertices n face.rows.length, input x = false) :
    (edgeColors ((face.rowsAt corner).map toRouting) ((face.rowsAt next).map toRouting)
      (face.tailVertex s.left) (face.tailVertex s.right) input).Perm
      (face.reducedStepImages corner s mark input) := by
  rw [face.reducedStepImages_eq corner s mark colored marked]
  apply (List.perm_ext_iff_of_nodup (edgeColors_nodup _ _ _ _ _) (face.stepImages_nodup _ _ _)).mpr
  intro output
  have len : ((face.rowsAt next).map toRouting).length = ((face.rowsAt corner).map toRouting).length := by
    simp [rowLength face]
  rw [mem_edgeColors_iff _ _ (portMem face _ _) (portMem face _ _) len
    (by simpa only [List.length_map, rowLength face] using padding)]
  constructor
  · rintro ⟨constant, _, step⟩
    exact (face.mem_stepImages s perm colored).mpr ⟨constant, step⟩
  · intro h
    obtain ⟨constant, step⟩ := (face.mem_stepImages s perm colored).mp h
    exact ⟨constant, face.step_preserves_mark corner s h colored marked, step⟩

def faceEdgeColors (corner next : Face.Corner) (s : Saddle) (input : Vertex → Bool) :
    List (Vertex → Bool) :=
  edgeColors ((face.rowsAt corner).map toRouting) ((face.rowsAt next).map toRouting)
    (face.tailVertex s.left) (face.tailVertex s.right) input

private theorem comparePath (mid : Face.Corner) (s t : Saddle)
    (first : face.permutationAt mid = switch (face.permutationAt .start) s)
    (second : face.permutationAt .finish = switch (face.permutationAt mid) t)
    {input : Vertex → Bool} (colored : Coloring (face.graph .start) input)
    (marked : input mark = true)
    (padding : ∀ x ∉ closedVertices n face.rows.length, input x = false) :
    ((faceEdgeColors face .start mid s input).flatMap (faceEdgeColors face mid .finish t)).Perm
      ((face.reducedStepImages .start s mark input).flatMap
        (face.reducedStepImages mid t mark)) := by
  have compareFirst := edgeColors_perm_reducedStepImages face .start mid s first colored marked padding
  refine (compareFirst.flatMap_right _).trans ?_
  have compareNext (l : Vertex → Bool) (hl : l ∈ face.reducedStepImages .start s mark input) :
      (faceEdgeColors face mid .finish t l).Perm (face.reducedStepImages mid t mark l) := by
    have h := compareFirst.mem_iff.mpr hl
    change l ∈ (edgeLabels _ _ _ _ _).map vertexColor at h
    obtain ⟨labels, hm, rfl⟩ := (List.mem_map (f := vertexColor)).mp h
    have hLabels := (List.mem_filter.mp hm).1
    apply edgeColors_perm_reducedStepImages face mid .finish t second
    · exact fun ⦃_ _⦄ path => vertexColor_constant _ hLabels path
    · exact vertexColor_mark _ hLabels
    · intro x hx
      exact vertexColor_outside _ hLabels (by simpa only [List.length_map, rowLength face])
  generalize hs : face.reducedStepImages .start s mark input = ls
  have inside (l : Vertex → Bool) (hl : l ∈ ls) :
      l ∈ face.reducedStepImages .start s mark input := hs ▸ hl
  clear hs
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (compareNext l (inside l List.mem_cons_self)).append
      (ih (fun l hl => inside l (List.mem_cons_of_mem _ hl)))

/-- The two paths on a braid face agree with multiplicities for the
finite target enumeration. -/
theorem edgeColors_face_commutes {input : Vertex → Bool}
    (colored : Coloring (face.graph .start) input) (marked : input mark = true)
    (padding : ∀ x ∉ closedVertices n face.rows.length, input x = false) :
    ((faceEdgeColors face .start .first .first input).flatMap
      (faceEdgeColors face .first .finish .second)).Perm
      ((faceEdgeColors face .start .second .second input).flatMap
        (faceEdgeColors face .second .finish .first)) :=
  (comparePath face .first .first .second rfl rfl colored marked padding).trans
    ((face.full_reduced_face_commutes mark colored).trans
      (comparePath face .second .second .first rfl rfl colored marked padding).symm)

end Face
end Jones.Khovanov.SaddleEnumeration
