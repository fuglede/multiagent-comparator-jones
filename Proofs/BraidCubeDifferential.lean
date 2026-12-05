import Proofs.ResolutionLabeling
import Proofs.CubeDifferential

/-!
# Square zero for the reduced braid differential

Enhancements are represented by a smoothing bit vector and a vertex
coloring. States that do not encode valid marked enhancements have an
empty differential, and all targets are valid enhancements.
-/

namespace Jones.Khovanov.BraidCubeDifferential

open ComponentGraph CutPermutation ResolutionComponents SmoothingOrientation
open BraidFaceQuotient FourTailFaces ResolutionLabeling
open CubeSigns CubeDifferential

abbrev Bits (word : BraidWord n) := Fin word.length → Bool
abbrev Enhancement (word : BraidWord n) := Bits word × (Vertex → Bool)

def smoothing (word : BraidWord n) (bits : Bits word) (i : Fin word.length) : SmoothRow n :=
  let c := word[i.val]
  (c.index, match c.sign with
    | .positive => bits i
    | .negative => !bits i)

def rows (word : BraidWord n) (bits : Bits word) : List (SmoothRow n) :=
  List.ofFn (smoothing word bits)

def resolved (word : BraidWord n) (bits : Bits word) : ResolvedRows n :=
  (rows word bits).map toRouting

def leftSource (word : BraidWord n) (i : Fin word.length) : Vertex :=
  source i.val word[i.val].index.val

def rightSource (word : BraidWord n) (i : Fin word.length) : Vertex :=
  source i.val (word[i.val].index.val + 1)

private theorem rowAt (word : BraidWord n) (bits : Bits word) (i : Fin word.length) :
    (rows word bits)[i.val]? = some (smoothing word bits i) := by
  simp [rows, i.isLt]

theorem rows_raise (word : BraidWord n) (bits : Bits word) (i : Fin word.length)
    (hi : bits i = false) :
    rows word (raise bits i) =
      (rows word bits).set i.val ((smoothing word bits i).1, !(smoothing word bits i).2) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k = i.val
  · subst k
    rw [rowAt, List.getElem?_set_self (by simp [rows])]
    unfold smoothing
    cases hs : word[i.val].sign <;> simp [raise, hi, hs]
  · rw [List.getElem?_set_ne (Ne.symm hk)]
    simp only [rows, List.getElem?_ofFn]
    split
    · congr 1
      unfold smoothing
      have ne : (⟨k, by assumption⟩ : Fin word.length) ≠ i := fun e => hk (congrArg Fin.val e)
      cases word[k].sign <;> simp [raise, ne]
    · rfl

private theorem raise_here (bits : Fin m → Bool) (i : Fin m) : raise bits i i = true := by
  simp [raise]

private theorem raise_there (bits : Fin m → Bool) {i j : Fin m} (ne : i ≠ j) :
    raise bits i j = bits j := by simp [raise, Ne.symm ne]

private theorem raise_commute (bits : Fin m → Bool) (i j : Fin m) :
    raise (raise bits i) j = raise (raise bits j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [raise, hi, hj]

def faceAt (word : BraidWord n) (bits : Bits word) (i j : Fin word.length)
    (ne : i ≠ j) : Face n where
  rows := rows word bits
  firstRow := i.val
  firstIndex := (smoothing word bits i).1
  firstBit := (smoothing word bits i).2
  secondRow := j.val
  secondIndex := (smoothing word bits j).1
  secondBit := (smoothing word bits j).2
  rows_ne := fun eq => ne (Fin.ext eq)
  first_spec := rowAt _ _ _
  second_spec := rowAt _ _ _

private theorem corner_first (word : BraidWord n) (bits : Bits word) {i j : Fin word.length}
    (ne : i ≠ j) (hi : bits i = false) :
    (faceAt word bits i j ne).rowsAt .first = rows word (raise bits i) :=
  (rows_raise _ _ _ hi).symm

private theorem corner_second (word : BraidWord n) (bits : Bits word) {i j : Fin word.length}
    (ne : i ≠ j) (hj : bits j = false) :
    (faceAt word bits i j ne).rowsAt .second = rows word (raise bits j) :=
  (rows_raise _ _ _ hj).symm

private theorem corner_finish (word : BraidWord n) (bits : Bits word) {i j : Fin word.length}
    (ne : i ≠ j) (hi : bits i = false) (hj : bits j = false) :
    (faceAt word bits i j ne).rowsAt .finish = rows word (raise (raise bits i) j) := by
  have b := raise_there bits ne
  have smooth : smoothing word (raise bits i) j = smoothing word bits j := by
    unfold smoothing
    rw [b]
  rw [rows_raise word (raise bits i) j (b.trans hj), smooth]
  change ((faceAt word bits i j ne).rowsAt .first).set j.val _ = _
  rw [corner_first _ _ ne hi]
  rfl

private theorem resolved_length (word : BraidWord n) (bits : Bits word) :
    (resolved word bits).length = word.length := by simp [resolved, rows]

def Valid (word : BraidWord n) (x : Enhancement word) : Prop :=
  Coloring (closedEdges (resolved word x.1)) x.2 ∧
    x.2 markedVertex = true ∧
    ∀ v, v ∉ closedVertices n word.length → x.2 v = false

def markedColorings (word : BraidWord n) (bits : Bits word) : List (Vertex → Bool) :=
  (colorings (resolved word bits) (fun _ => false)).filter (· markedVertex)

theorem mem_markedColorings (word : BraidWord n) (bits : Bits word) (input : Vertex → Bool) :
    input ∈ markedColorings word bits ↔ Valid word (bits,input) := by
  simp only [markedColorings, List.mem_filter, mem_colorings, resolved_length, Valid]
  exact ⟨fun ⟨⟨hc,ho⟩,hm⟩ => ⟨hc,hm,ho⟩, fun ⟨hc,hm,ho⟩ => ⟨⟨hc,ho⟩,hm⟩⟩

theorem markedColorings_nodup (word : BraidWord n) (bits : Bits word) :
    (markedColorings word bits).Nodup :=
  (colorings_nodup _ _).filter _

noncomputable def edge (word : BraidWord n) (i : Fin word.length)
    (x : Enhancement word) : List (Enhancement word) := by
  classical
  exact if x.1 i = true then [] else if Valid word x then
    ((saddleImages (resolved word x.1) (resolved word (raise x.1 i))
      (leftSource word i) (rightSource word i) x.2).filter (· markedVertex)).map
      (fun lab => (raise x.1 i, lab))
    else []

theorem edge_raises (word : BraidWord n) (i : Fin word.length)
    {x y : Enhancement word} (h : y ∈ edge word i x) : x.1 i = false ∧ y.1 = raise x.1 i := by
  classical
  unfold edge at h
  split at h
  · exact (List.not_mem_nil h).elim
  · rename_i disabled
    have uphill : x.1 i = false := Bool.eq_false_iff.mpr disabled
    split at h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact ⟨uphill, rfl⟩
    · exact (List.not_mem_nil h).elim

theorem edge_target_valid (word : BraidWord n) (i : Fin word.length)
    {x y : Enhancement word} (h : y ∈ edge word i x) : Valid word y := by
  classical
  unfold edge at h
  split at h
  · exact (List.not_mem_nil h).elim
  · split at h
    · rename_i valid
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, mark⟩ := List.mem_filter.mp hl
      have hAll := (List.mem_filter.mp hm).1
      obtain ⟨colored, outside⟩ := (mem_colorings _).mp hAll
      refine ⟨colored, mark, fun v hv => ?_⟩
      exact (outside v (by simpa only [resolved_length] using hv)).trans (valid.2.2 v hv)
    · exact (List.not_mem_nil h).elim

private theorem edge_eq_of_face (word : BraidWord n) (face : Face n) (corner next : Face.Corner)
    (s : Saddle) (i : Fin word.length) {bits : Bits word} {input : Vertex → Bool}
    (hi : bits i = false) (valid : Valid word (bits,input))
    (currentRows : face.rowsAt corner = rows word bits)
    (nextRows : face.rowsAt next = rows word (raise bits i))
    (left : face.tailVertex s.left = leftSource word i)
    (right : face.tailVertex s.right = rightSource word i)
    (perm : face.permutationAt next = switch (face.permutationAt corner) s) :
    edge word i (bits,input) =
      (faceEdge face corner next s input).map (fun lab => (raise bits i, lab)) := by
  classical
  have hc : Coloring (face.graph corner) input := by
    simpa [Face.graph, currentRows, resolved] using valid.1
  have images : faceEdge face corner next s input =
      saddleImages (resolved word bits) (resolved word (raise bits i))
        (leftSource word i) (rightSource word i) input := by
    rw [faceEdge, currentRows, nextRows, left, right]
    rfl
  have hFilter : (faceEdge face corner next s input).filter (· markedVertex) =
      faceEdge face corner next s input :=
    List.filter_eq_self.mpr fun _ hl => faceEdge_preservesMark face corner next s perm hc hl valid.2.1
  simp only [edge, hi, Bool.false_eq_true, ite_false, valid, ite_true]
  rw [← images, hFilter]

private theorem path_eq_of_face (word : BraidWord n) (face : Face n) (mid : Face.Corner)
    (s t : Saddle) (i j : Fin word.length) {bits : Bits word} {input : Vertex → Bool}
    (ne : i ≠ j) (hi : bits i = false) (hj : bits j = false) (valid : Valid word (bits,input))
    (startRows : face.rowsAt .start = rows word bits)
    (midRows : face.rowsAt mid = rows word (raise bits i))
    (endRows : face.rowsAt .finish = rows word (raise (raise bits i) j))
    (l₁ : face.tailVertex s.left = leftSource word i)
    (r₁ : face.tailVertex s.right = rightSource word i)
    (l₂ : face.tailVertex t.left = leftSource word j)
    (r₂ : face.tailVertex t.right = rightSource word j)
    (p₁ : face.permutationAt mid = switch (face.permutationAt .start) s)
    (p₂ : face.permutationAt .finish = switch (face.permutationAt mid) t) :
    ((edge word i (bits,input)).flatMap (edge word j)) =
      ((faceEdge face .start mid s input).flatMap (faceEdge face mid .finish t)).map
        (fun lab => (raise (raise bits i) j, lab)) := by
  have first := edge_eq_of_face word face .start mid s i hi valid startRows midRows l₁ r₁ p₁
  rw [first, List.flatMap_map, List.map_flatMap]
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro lab hl
  have validMid : Valid word (raise bits i, lab) :=
    edge_target_valid word i (first.symm ▸ List.mem_map_of_mem hl)
  exact edge_eq_of_face word face mid .finish t j ((raise_there bits ne).trans hj)
    validMid midRows endRows l₂ r₂ p₂

theorem braid_face (word : BraidWord n) (i j : Fin word.length) (x : Enhancement word)
    (ne : i ≠ j) (hi : x.1 i = false) (hj : x.1 j = false) :
    ((edge word i x).flatMap (edge word j)).Perm ((edge word j x).flatMap (edge word i)) := by
  classical
  obtain ⟨bits,input⟩ := x
  by_cases valid : Valid word (bits,input)
  · let face := faceAt word bits i j ne
    have hc : Coloring (face.graph .start) input := valid.1
    have hf := corner_finish word bits ne hi hj
    have hf' : face.rowsAt .finish = rows word (raise (raise bits j) i) :=
      hf.trans (congrArg (rows word) (raise_commute bits i j))
    rw [path_eq_of_face word face .first .first .second i j ne hi hj valid rfl
          (corner_first _ _ ne hi) hf rfl rfl rfl rfl rfl rfl,
      path_eq_of_face word face .second .second .first j i (Ne.symm ne) hj hi valid rfl
          (corner_second _ _ ne hj) hf' rfl rfl rfl rfl rfl rfl,
      raise_commute bits j i]
    exact (uniform_face_commutes face hc).map _
  · simp [edge, valid]

noncomputable def braidCube (word : BraidWord n) : CubeSteps word.length (Enhancement word) where
  bits := Prod.fst
  edge := edge word
  disabled := by intro i x h; simp [edge, h]
  raised := fun i x y h => (congrFun (edge_raises word i h).2 i).trans (raise_here x.1 i)
  unchanged := fun i j x y ne h =>
    (congrFun (edge_raises word i h).2 j).trans (raise_there x.1 ne)
  face := braid_face word

noncomputable def signedSquareCoefficient (word : BraidWord n) (x y : Enhancement word) : Int := by
  classical
  exact (braidCube word).signedSquareCoefficient x y

noncomputable def unsignedSquareMultiplicity (word : BraidWord n) (x y : Enhancement word) : Nat := by
  classical
  let d := (braidCube word).differential
  exact (d x |>.flatMap d).count y

theorem signed_braid_differential_squared (word : BraidWord n) (x y : Enhancement word) :
    signedSquareCoefficient word x y = 0 := by
  classical
  exact (braidCube word).signed_differential_squared x y

theorem braid_differential_squared_mod_two (word : BraidWord n) (x y : Enhancement word) :
    unsignedSquareMultiplicity word x y % 2 = 0 := by
  classical
  exact (braidCube word).differential_squared_mod_two x y

end Jones.Khovanov.BraidCubeDifferential
