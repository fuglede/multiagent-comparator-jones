import Proofs.SmoothingBlockCheck
import Proofs.SmoothingBlockEmbedding
import Proofs.SmoothingIdentityDiagram
import Proofs.JonesCyclicInvariance

/-!
# Checked local bracket identities in an arbitrary braid

Each local state contributes its boundary diagram, its exponent, and
its interior loop factor. In the Artin moves there is at most one
interior loop per state. Expanding that factor gives positive and
negative monomials with prescribed boundary diagrams.
-/

namespace Jones.SmoothingBlockReduction

open ComponentGraph ResolutionComponents DirectedCutComponents

private abbrev State (k : Nat) := Rows k × Int
abbrev DiagramMonomial := List Edge × Int
abbrev SignedMonomial := DiagramMonomial × Bool

/-- Position the local strands in the ambient word. The adjacency
condition is checked separately for the generators being used. -/
structure Placement (k n : Nat) where
  column : Nat → Nat
  gap : Fin k → Fin n
  valid : ∀ c ≤ k, column c ≤ n
  injective : ∀ x ≤ k, ∀ y ≤ k, column x = column y → x = y

namespace Placement

variable {k n : Nat} (place : Placement k n)

def word (w : BraidWord k) : BraidWord n := w.map fun c => ⟨place.gap c.index,c.sign⟩

def respects (w : BraidWord k) : Prop :=
  ∀ i ∈ w.map Crossing.index,
    place.column i.val = (place.gap i).val ∧ place.column (i.val+1) = (place.gap i).val+1

private theorem states_indices (w : BraidWord k) (state : State k)
    (hs : state ∈ bracketStates w) : state.1.map Prod.fst = w.map Crossing.index := by
  induction w generalizing state with
  | nil =>
    simp [bracketStates] at hs
    subst state
    rfl
  | cons c w ih =>
    obtain ⟨⟨rows,s⟩,hm,hs⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ih (rows,s) hm]

private def embedding (w : BraidWord k) (hw : place.respects w) (state : State k)
    (hs : state ∈ bracketStates w) : Embedding k n state.1 where
  column := place.column
  gap := place.gap
  valid := place.valid
  injective := place.injective
  adjacent := fun row hr => hw row.1 (states_indices w state hs ▸ List.mem_map_of_mem hr)

private theorem bracketStates_word (w : BraidWord k) :
    bracketStates (place.word w) =
      (bracketStates w).map fun (rs,s) => (rs.map (fun (i,route) => (place.gap i,route)),s) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change bracketStates (⟨place.gap c.index,c.sign⟩ :: place.word w) = _
    simp only [List.map_cons, bracketStates, ih, List.flatMap_map, List.map_flatMap, List.map_nil]

end Placement

/-- Expand the interior loop of a local state into its two monomials.
The validity check ensures that this is used only for zero or one loop. -/
private def expandState (s : State k) : List SignedMonomial :=
  let diagram := boundaryDiagram s.1
  if interiorCircles s.1 = 0 then [((diagram,s.2),true)]
  else [((diagram,s.2-2),false),((diagram,s.2+2),false)]

def monomials (w : BraidWord k) : List SignedMonomial := (bracketStates w).flatMap expandState

def positiveMonomials (terms : List SignedMonomial) : List DiagramMonomial :=
  (terms.filter Prod.snd).map Prod.fst

def negativeMonomials (terms : List SignedMonomial) : List DiagramMonomial :=
  (terms.filter (not ∘ Prod.snd)).map Prod.fst

def checkStates (w : BraidWord k) : Bool :=
  (bracketStates w).all fun s => checkBoundary s.1 && decide (interiorCircles s.1 ≤ 1)

private def signedValue (weight : DiagramMonomial → Int) (s : SignedMonomial) : Int :=
  if s.2 then weight s.1 else -weight s.1

private theorem sum_signedValue (weight : DiagramMonomial → Int) (terms : List SignedMonomial) :
    (terms.map (signedValue weight)).sum =
      ((positiveMonomials terms).map weight).sum - ((negativeMonomials terms).map weight).sum := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    obtain ⟨term,plus⟩ := term
    cases plus <;>
      simp only [List.map_cons, List.sum_cons, signedValue, positiveMonomials, negativeMonomials,
        List.filter_cons, Function.comp_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at ih ⊢ <;> omega

private theorem sum_perm (weight : α → Int) {xs ys : List α} (perm : xs.Perm ys) :
    (xs.map weight).sum = (ys.map weight).sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y xs => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

private theorem sum_signed_perm (weight : DiagramMonomial → Int) (left right : List SignedMonomial)
    (equal : (positiveMonomials left ++ negativeMonomials right).Perm
      (positiveMonomials right ++ negativeMonomials left)) :
    (left.map (signedValue weight)).sum = (right.map (signedValue weight)).sum := by
  have same := sum_perm weight equal
  simp only [List.map_append, List.sum_append] at same
  rw [sum_signedValue, sum_signedValue]
  omega

private theorem sum_flatMap (xs : List α) (f : α → List Int) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem diagramCount_positive {n : Nat} (diagram : List Edge) (tail : Rows n) :
    0 < diagramCount diagram tail := by
  let vertices := closedVertices n (1+tail.length)
  let edges := diagram ++ Reduction.contextEdges tail
  have perm := fold_flatten_perm edges (singletons vertices)
  have present : (0,0) ∈ (edges.foldl joinComponents (singletons vertices)).flatten :=
    perm.mem_iff.mpr (by simp [vertices,mem_closedVertices])
  obtain ⟨c,hc,_⟩ := List.mem_flatten.mp present
  exact List.length_pos_of_mem hc

private def wordWeight (place : Placement k n) (after : State n) (e : Int)
    (term : DiagramMonomial) : Int :=
  loopPowerCoefficient (diagramCount (embedDiagram k n place.column term.1) after.1 - 1)
    (e - (term.2 + after.2))

private theorem state_value (place : Placement k n) {w : BraidWord k}
    (respect : place.respects w) (ok : checkStates w = true)
    (before : State k) (member : before ∈ bracketStates w) (after : State n) (e : Int) :
    loopPowerCoefficient
      (componentCount ((before.1.map (fun (i,route) => (place.gap i,route))) ++ after.1) - 1)
      (e - (before.2 + after.2)) =
    ((expandState before).map (signedValue (wordWeight place after e))).sum := by
  have good := List.all_eq_true.mp ok _ member
  simp only [Bool.and_eq_true] at good
  obtain ⟨block, circles⟩ := good
  have small := of_decide_eq_true circles
  let red := (place.embedding w respect before member).reduction
    (reductionOfCheck before.1 _ _ block)
  have count := red.componentCount_eq after.1
  change componentCount ((before.1.map (fun (i,route) => (place.gap i,route))) ++ after.1) =
    diagramCount (embedDiagram k n place.column (boundaryDiagram before.1)) after.1 +
      interiorCircles before.1 at count
  rw [count]
  by_cases zero : interiorCircles before.1 = 0
  · simp [expandState,zero,signedValue,wordWeight]
  · have one : interiorCircles before.1 = 1 := by omega
    let d := diagramCount (embedDiagram k n place.column (boundaryDiagram before.1)) after.1
    have pos : 0 < d := diagramCount_positive _ _
    have succ : d + interiorCircles before.1 - 1 = (d - 1) + 1 := by omega
    change loopPowerCoefficient (d + interiorCircles before.1 - 1) (e - (before.2 + after.2)) = _
    rw [succ, loopPowerCoefficient]
    simp only [expandState, zero, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      signedValue, Bool.false_eq_true, Int.add_zero, wordWeight]
    rw [show e - (before.2 + after.2) - 2 = e - (before.2 + 2 + after.2) by omega,
      show e - (before.2 + after.2) + 2 = e - (before.2 - 2 + after.2) by omega]
    dsimp only [d]
    omega

private theorem bracketCoefficient_expand (place : Placement k n) (w : BraidWord k)
    (respect : place.respects w) (ok : checkStates w = true) (tail : BraidWord n) (e : Int) :
    bracketCoefficient (place.word w ++ tail) e =
      ((bracketStates tail).map fun after =>
        ((monomials w).map (signedValue (wordWeight place after e))).sum).sum := by
  simp only [bracketCoefficient, bracketStates_append, place.bracketStates_word, List.map_flatMap,
    List.map_map, sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro after _
  simp only [monomials, List.map_flatMap, sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro before member
  exact state_value place respect ok before member after e

/-- An exact comparison of the local state sums is valid with arbitrary
ambient strands and an arbitrary suffix. -/
theorem bracketCoefficient_of_monomials (place : Placement k n) (u v : BraidWord k)
    (hu : place.respects u) (hv : place.respects v)
    (checkedU : checkStates u = true) (checkedV : checkStates v = true)
    (equal : (positiveMonomials (monomials u) ++ negativeMonomials (monomials v)).Perm
      (positiveMonomials (monomials v) ++ negativeMonomials (monomials u)))
    (tail : BraidWord n) (e : Int) :
    bracketCoefficient (place.word u ++ tail) e = bracketCoefficient (place.word v ++ tail) e := by
  rw [bracketCoefficient_expand place u hu checkedU, bracketCoefficient_expand place v hv checkedV]
  congr 1
  apply List.map_congr_left
  intro after _
  exact sum_signed_perm (wordWeight place after e) _ _ equal

private theorem mem_embed_identity (place : Placement k n) (edge : Edge) :
    edge ∈ embedDiagram k n place.column (identityDiagram k) ↔ edge ∈ identityDiagram n := by
  have localColumn (c : Nat) (hc : c ≤ k) :
      ((0,place.column c),(1,place.column c)) ∈
        embedDiagram k n place.column (identityDiagram k) := by
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨((0,c),(1,c)), List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    simp [show c ≠ k+1 by omega]
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hm
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
      have hc' := Nat.le_of_lt_succ (List.mem_range.mp hc)
      exact List.mem_map.mpr ⟨place.column c, List.mem_range.mpr (by have := place.valid c hc'; omega),
        by simp [show c ≠ k+1 by omega]⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨c, (List.mem_filter.mp hc).1, rfl⟩
  · intro hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    by_cases active : c ∈ (List.range (k+1)).map place.column
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp active
      exact localColumn x (Nat.le_of_lt_succ (List.mem_range.mp hx))
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simpa using active⟩, rfl⟩

private theorem embed_identity_count (place : Placement k n) (tail : Rows n) :
    diagramCount (embedDiagram k n place.column (identityDiagram k)) tail = componentCount tail := by
  rw [← identityDiagram_count tail]
  have same (edge : Edge) :
      edge ∈ embedDiagram k n place.column (identityDiagram k) ++ Reduction.contextEdges tail ↔
        edge ∈ identityDiagram n ++ Reduction.contextEdges tail := by
    simp only [List.mem_append, mem_embed_identity]
  have valid (edge : Edge) (he : edge ∈ identityDiagram n ++ Reduction.contextEdges tail) :
      edge.1 ∈ closedVertices n (1+tail.length) ∧ edge.2 ∈ closedVertices n (1+tail.length) := by
    rcases List.mem_append.mp he with straight | suffix
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp straight
      have bound := Nat.le_of_lt_succ (List.mem_range.mp hc)
      exact ⟨mem_closedVertices.mpr ⟨by simp,bound⟩,mem_closedVertices.mpr ⟨by simp,bound⟩⟩
    · exact contextEdge_valid tail edge suffix
  unfold diagramCount
  refine graphComponentCount_congr _ _ _ (closedVertices_nodup _ _)
    (fun edge he => valid edge ((same edge).mp he)) valid (fun _ _ => ?_)
  exact ⟨Connected.map id _ _ (fun edge h => .edge ((same edge).mp h)),
    Connected.map id _ _ (fun edge h => .edge ((same edge).mpr h))⟩

/-- A local expansion equal to a straight diagram can be deleted. -/
theorem bracketCoefficient_of_identity (place : Placement k n) (w : BraidWord k)
    (respect : place.respects w) (checked : checkStates w = true)
    (equal : (positiveMonomials (monomials w)).Perm
      ((identityDiagram k,0) :: negativeMonomials (monomials w)))
    (tail : BraidWord n) (e : Int) :
    bracketCoefficient (place.word w ++ tail) e = bracketCoefficient tail e := by
  rw [bracketCoefficient_expand place w respect checked, bracketCoefficient]
  congr 1
  apply List.map_congr_left
  intro after _
  let identity : List SignedMonomial := [((identityDiagram k,0),true)]
  have same := sum_signed_perm (wordWeight place after e) (monomials w) identity
    (by simpa [identity, positiveMonomials, negativeMonomials] using equal)
  simpa [identity, signedValue, wordWeight, embed_identity_count] using same

end Jones.SmoothingBlockReduction
