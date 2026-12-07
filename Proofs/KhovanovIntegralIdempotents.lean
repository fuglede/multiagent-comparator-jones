import Proofs.KhovanovUnreducedIntegral
import Proofs.BarNatanEdgeTensor

/-! Signed local coefficients for the reduced Bar–Natan deformation
at H = 1. The idempotents are 1 − X and X. -/

namespace Jones.Khovanov.IntegralIdempotents

open ComponentGraph ResolutionComponents ChainBasis
open BasepointSaddle (ordinaryMerge ordinarySplit integralMergeCorrection integralSplitCorrection
  twoCircleLabels mul_sum_map)

/-- Coefficients expressing 1 − X and X in the monomial basis. -/
def toMonomial (source target : Bool) : Int :=
  if source then (if target then 1 else 0) else (if target then -1 else 1)

/-- Coefficients expressing 1 and X in the idempotent basis. -/
def fromMonomial (source target : Bool) : Int :=
  if !source || target then 1 else 0

def merge (left right target : Bool) : Int :=
  ordinaryMerge left right target + integralMergeCorrection left right target

def split (source left right : Bool) : Int :=
  ordinarySplit source left right + integralSplitCorrection source left right

theorem to_from (a b : Bool) :
    toMonomial a false * fromMonomial false b + toMonomial a true * fromMonomial true b =
      (if a = b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem from_to (a b : Bool) :
    fromMonomial a false * toMonomial false b + fromMonomial a true * toMonomial true b =
      (if a = b then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- Products of different idempotents vanish. Both equal-color products
have positive coefficient. -/
theorem merge_idempotents (a b t : Bool) :
    (twoCircleLabels.map fun x =>
      toMonomial a x.1 * toMonomial b x.2 * merge x.1 x.2 t).sum =
      if a = b then toMonomial a t else 0 := by
  cases a <;> cases b <;> cases t <;> decide

/-- A split sends X to X ⊗ X and 1 − X to −(1 − X) ⊗ (1 − X).
In particular there is no mixed idempotent output. -/
theorem split_idempotent_coordinates (s a b : Bool) :
    (twoCircleLabels.map fun x =>
      split s x.1 x.2 * fromMonomial x.1 a * fromMonomial x.2 b).sum =
      if a = b then (if a then 1 else -1) * fromMonomial s a else 0 := by
  cases s <;> cases a <;> cases b <;> decide

theorem merge_twist (a b t : Bool) : merge a b t = merge b a t := by
  cases a <;> cases b <;> cases t <;> decide

theorem split_twist (s a b : Bool) : split s a b = split s b a := by
  cases s <;> cases a <;> cases b <;> decide

theorem merge_toggle (a t : Bool) : merge true (!a) t = merge true a t := by
  cases a <;> cases t <;> decide

theorem split_toggle (a s : Bool) : split s false (!a) = -split s false a := by
  cases a <;> cases s <;> decide

/-- Tensor a circle change of basis over the closed components. -/
def tensor (matrix : Bool → Bool → Int) (cs : Components) (u v : Vertex → Bool) : Int :=
  (cs.map fun c => matrix (u (c.headD mark)) (v (c.headD mark))).prod

private theorem tensor_parity (matrix : Bool → Bool → Int)
    (localParity : ∀ a b, UnreducedCube.parity (matrix a b) = BarNatanLocalAlgebra.changeBasis a b)
    (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows)) :
    UnreducedCube.parity (tensor matrix (closedComponents rows) (vertexColor s) (vertexColor t)) =
      BarNatanBasisChange.coefficient s t := by
  have cs (blocks : Components) (u v : Vertex → Bool) :
      UnreducedCube.parity (tensor matrix blocks u v) =
        BarNatanBasisChange.coefficient (readColor blocks u) (readColor blocks v) := by
    rw [BarNatanEdgeTensor.coefficient_readColor]
    unfold tensor
    induction blocks with
    | nil => rfl
    | cons c rest ih =>
      rw [List.map_cons, List.prod_cons, UnreducedCube.parity_mul, localParity, ih, List.all_cons]
  have h := cs (closedComponents rows) (vertexColor s) (vertexColor t)
  simpa only [readColor_vertexColor rows hs, readColor_vertexColor rows ht] using h

theorem tensor_toMonomial_parity (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows)) :
    UnreducedCube.parity (tensor toMonomial (closedComponents rows) (vertexColor s) (vertexColor t)) =
      BarNatanBasisChange.coefficient s t :=
  tensor_parity toMonomial (by intro a b; cases a <;> cases b <;> decide) rows hs ht

theorem tensor_fromMonomial_parity (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows)) :
    UnreducedCube.parity (tensor fromMonomial (closedComponents rows) (vertexColor s) (vertexColor t)) =
      BarNatanBasisChange.coefficient s t :=
  tensor_parity fromMonomial (by intro a b; cases a <;> cases b <;> decide) rows hs ht

private theorem sum_labeling_tensor (cs : Components) (factor : List Vertex → Bool → Int) :
    ((labelings cs).map fun l => (l.map fun p => factor p.1 p.2).prod).sum =
    (cs.map fun c => if c.contains mark then factor c true else factor c false + factor c true).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have branch (a : Bool) :
        (((labelings cs).map fun l => (c,a) :: l).map fun l => (l.map fun p => factor p.1 p.2).prod).sum =
        factor c a * (cs.map fun d => if d.contains mark then factor d true else factor d false + factor d true).prod := by
      simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons, ← mul_sum_map, ih]
    by_cases h : c.contains mark = true
    · simp only [labelings, h, ↓reduceIte, branch, List.map_cons, List.prod_cons]
    · rw [labelings, ite_eq_right h, List.map_append, List.sum_append, branch, branch]
      simp only [List.map_cons, List.prod_cons, ite_eq_right h, Int.add_mul]

private theorem tensor_multiply (cs : Components) (f g : List Vertex → Int) :
    (cs.map f).prod * (cs.map g).prod = (cs.map fun c => f c * g c).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.prod_cons, ← ih]; ac_rfl

private theorem tensor_labeling_product (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) (f : List Vertex → Bool → Int) :
    ((closedComponents rows).map fun c => f c (vertexColor l (c.headD mark))).prod =
      (l.map fun p => f p.1 p.2).prod := by
  have read := readColor_vertexColor rows hl
  simpa only [readColor, List.map_map, Function.comp_def] using
    congrArg (fun ls : Labeling => (ls.map fun p => f p.1 p.2).prod) read

/-- A tensor matrix may use a different local rule on the marked circle. -/
def weightedTensor (matrix : List Vertex → Bool → Bool → Int) (cs : Components)
    (u v : Vertex → Bool) : Int :=
  (cs.map fun c => matrix c (u (c.headD mark)) (v (c.headD mark))).prod

/-- Local inverse matrices contract to the identity over the reduced
labeling list, with the marked circle fixed at X. -/
theorem weightedTensor_inverse (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows))
    (A B : List Vertex → Bool → Bool → Int)
    (unmarked : ∀ c, c.contains mark = false → ∀ a b,
      A c a false * B c false b + A c a true * B c true b = if a = b then 1 else 0)
    (marked : ∀ c, c.contains mark = true → A c true true * B c true true = 1) :
    ((labelings (closedComponents rows)).map fun l =>
      weightedTensor A (closedComponents rows) (vertexColor s) (vertexColor l) *
      weightedTensor B (closedComponents rows) (vertexColor l) (vertexColor t)).sum =
      (if s = t then 1 else 0) := by
  classical
  let cs := closedComponents rows
  let f (c : List Vertex) (x : Bool) :=
    A c (vertexColor s (c.headD mark)) x * B c x (vertexColor t (c.headD mark))
  have product := sum_labeling_tensor cs f
  have pointwise (l : Labeling) (hl : l ∈ labelings cs) :
      weightedTensor A cs (vertexColor s) (vertexColor l) *
        weightedTensor B cs (vertexColor l) (vertexColor t) =
      (l.map fun p => f p.1 p.2).prod := by
    unfold weightedTensor
    rw [tensor_multiply]
    exact tensor_labeling_product rows hl f
  rw [List.map_congr_left pointwise, product]
  have head (c : List Vertex) (hc : c ∈ cs) : c.headD mark ∈ c := by
    have ne := closedComponents_nonempty hc
    cases c <;> simp_all
  have localTerm (c : List Vertex) (hc : c ∈ cs) :
      (if c.contains mark then f c true else f c false + f c true) =
      (if vertexColor s (c.headD mark) = vertexColor t (c.headD mark) then 1 else 0) := by
    by_cases h : c.contains mark = true
    · have hm := List.contains_iff_mem.mp h
      have sCol := (BarNatanEdgeTensor.vertexColor_constantOn rows hs c hc _ (head c hc) mark hm).trans
        (vertexColor_mark rows hs)
      have tCol := (BarNatanEdgeTensor.vertexColor_constantOn rows ht c hc _ (head c hc) mark hm).trans
        (vertexColor_mark rows ht)
      rw [ite_eq_left h]
      dsimp only [f]
      rw [sCol, tCol]
      exact marked c h
    · simpa only [ite_eq_right h, f] using
        unmarked c (Bool.eq_false_iff.mpr h) (vertexColor s (c.headD mark)) (vertexColor t (c.headD mark))
  rw [List.map_congr_left localTerm]
  have delta (blocks : Components) :
      (blocks.map fun c => if vertexColor s (c.headD mark) = vertexColor t (c.headD mark) then 1 else (0 : Int)).prod =
      (if ∀ c ∈ blocks, vertexColor s (c.headD mark) = vertexColor t (c.headD mark) then 1 else 0) := by
    induction blocks with
    | nil => simp
    | cons c rest ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases same : vertexColor s (c.headD mark) = vertexColor t (c.headD mark) <;>
        simp only [List.forall_mem_cons, same, true_and, false_and, ite_true, ite_false, Int.one_mul, Int.zero_mul]
  rw [delta]
  congr 1
  apply propext
  constructor
  · intro same
    rw [← readColor_vertexColor rows hs, ← readColor_vertexColor rows ht]
    exact List.map_congr_left (fun c hc => congrArg (c, ·) (same c hc))
  · rintro rfl c _
    rfl

/-- Evaluating the idempotent coordinates of an expanded reduced
labeling returns its original coordinate, including on the marked circle. -/
theorem tensor_to_from (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows)) :
    ((labelings (closedComponents rows)).map fun l =>
      tensor toMonomial (closedComponents rows) (vertexColor s) (vertexColor l) *
      tensor fromMonomial (closedComponents rows) (vertexColor l) (vertexColor t)).sum =
       (if s = t then 1 else 0) := by
  exact weightedTensor_inverse rows hs ht (fun _ => toMonomial) (fun _ => fromMonomial)
    (fun _ _ => to_from) (fun _ _ => rfl)

end Jones.Khovanov.IntegralIdempotents
