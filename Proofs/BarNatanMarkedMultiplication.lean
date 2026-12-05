import Proofs.BarNatanDualTensor
import Proofs.BarNatanFilteredComplex

/-! Multiplication by X at a vertex lowers quantum filtration by at most two. -/

namespace Jones.Khovanov.BarNatanConjugation

open ConcreteCube ComponentGraph ChainBasis ResolutionComponents Linearization Pivot
open BarNatanLocalAlgebra
open BarNatanBasisChange (changeCube head_label)

private abbrev coeff := BarNatanBasisChange.coefficient

private def gate (tracked : List Vertex) (labels : Labeling) : Bool :=
  labels.all fun p => if p.1 = tracked then p.2 else true

private def weightedCoefficient (tracked : List Vertex) (cs : Components) (s t : Labeling) : Bool :=
  sum (labelings cs) (fun m => coeff s m && gate tracked m && coeff m t)

private def localTerm (tracked c : List Vertex) (a b x : Bool) : Bool :=
  (changeBasis a x && (if c = tracked then x else true)) && changeBasis x b

private theorem weighted_cons (tracked c : List Vertex) (cs : Components) (a b : Bool) (s t : Labeling) :
    weightedCoefficient tracked (c :: cs) ((c,a) :: s) ((c,b) :: t) =
      ((if c.contains mark then localTerm tracked c a b true
        else localTerm tracked c a b false ^^ localTerm tracked c a b true) && weightedCoefficient tracked cs s t) := by
  have branch (x : Bool) :
      sum ((labelings cs).map (fun m => (c,x) :: m))
        (fun m => coeff ((c,a) :: s) m && gate tracked m && coeff m ((c,b) :: t)) =
        (localTerm tracked c a b x && weightedCoefficient tracked cs s t) := by
    rw [sum_map_eq, weightedCoefficient, ← sum_and_left]
    apply sum_congr
    intro m _
    simp [localTerm, gate, coeff, BarNatanBasisChange.coefficient, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  change sum (labelings (c :: cs)) (fun m => coeff ((c,a) :: s) m && gate tracked m && coeff m ((c,b) :: t)) = _
  by_cases marked : c.contains mark = true
  · rw [labelings, ite_eq_left marked, branch, ite_eq_left marked]
  · rw [labelings, ite_eq_right marked, sum_append, branch, branch, ite_eq_right marked,
      Bool.and_xor_distrib_right]

private def allowance (tracked : List Vertex) (cs : Components) : Int :=
  if tracked ∈ cs then 2 else 0

private theorem weighted_degree (tracked : List Vertex) (cs : Components) (nd : cs.Nodup)
    {s t : Labeling} (hs : s ∈ labelings cs) (ht : t ∈ labelings cs)
    (h : weightedCoefficient tracked cs s t = true) :
    labelDegree s ≤ labelDegree t + allowance tracked cs := by
  induction cs generalizing s t with
  | nil =>
    have hs' : s = [] := by simpa [labelings] using hs
    have ht' : t = [] := by simpa [labelings] using ht
    simp [hs', ht', allowance, labelDegree]
  | cons c cs ih =>
    obtain ⟨a,s',rfl,hs'⟩ := head_label hs
    obtain ⟨b,t',rfl,ht'⟩ := head_label ht
    rw [weighted_cons, Bool.and_eq_true] at h
    obtain ⟨notTail, ndTail⟩ := List.nodup_cons.mp nd
    have bound := ih ndTail hs' ht' h.2
    have degree (x : Bool) (l : Labeling) : labelDegree ((c,x) :: l) =
        (if c.contains mark then 0 else labelWeight x) + labelDegree l := rfl
    rw [degree, degree]
    by_cases trackedHere : c = tracked
    · have hnot : tracked ∉ cs := by simpa only [trackedHere] using notTail
      have allow : allowance tracked (c :: cs) = 2 := by simp [allowance, trackedHere]
      rw [allowance, ite_eq_right hnot] at bound
      rw [allow]
      have head : (if c.contains mark then 0 else labelWeight a) ≤
          (if c.contains mark then 0 else labelWeight b) + 2 := by
        by_cases marked : c.contains mark = true
        · simp only [marked, ite_true]; decide
        · rw [ite_eq_right marked, ite_eq_right marked]
          cases a <;> cases b <;> decide
      omega
    · have allow : allowance tracked (c :: cs) = allowance tracked cs := by
        simp [allowance, Ne.symm trackedHere]
      rw [allow]
      by_cases marked : c.contains mark = true
      · simpa only [marked, ite_true, Int.zero_add] using bound
      · have localEq : a = b := by
          have term := h.1
          simp only [ite_eq_right marked, localTerm, ite_eq_right trackedHere, Bool.and_true,
            changeBasis_squared, beq_iff_eq] at term
          exact term
        rw [localEq]
        omega

private theorem gate_color (rows : ResolvedRows n) {tracked : List Vertex}
    (hc : tracked ∈ closedComponents rows) {x : Vertex} (hx : x ∈ tracked) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) : gate tracked l = vertexColor l x := by
  have proj := ((mem_labelings_iff _ _).mp hl).1
  apply Bool.eq_iff_iff.mpr
  rw [gate, List.all_eq_true]
  constructor
  · intro test
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (proj ▸ hc)
    rw [vertexColor_of_circle rows hl hp hx]
    simpa using test p hp
  · intro color p hp
    by_cases eq : p.1 = tracked
    · rw [ite_eq_left eq]
      have member : x ∈ p.1 := eq.symm ▸ hx
      exact (vertexColor_of_circle rows hl hp member).symm.trans color
    · rw [ite_eq_right eq]

/-- Multiplication by X on the circle through `x`, expressed in the monomial basis. -/
def multiplyAt {w : BraidWord n} (x : Vertex) (v : Vector (State w)) : Vector (State w) :=
  changeCube (fun m => m.color x && changeCube v m)

private theorem multiplyAt_coefficients {w : BraidWord n} {x : Vertex} {t : State w}
    {tracked : List Vertex} (hc : tracked ∈ closedComponents (rows w t.bits)) (hx : x ∈ tracked)
    (v : Vector (State w)) :
    multiplyAt x v t = sum (fiber w t.bits) (fun s =>
      v s && weightedCoefficient tracked (closedComponents (rows w t.bits)) s.labels t.labels) := by
  unfold multiplyAt
  rw [changeCube_eq_transform, changeCube_eq_transform]
  change sum (fiber w t.bits) (fun m => (m.color x && transform v m) && coeff m.labels t.labels) = _
  calc
    _ = sum (fiber w t.bits) (fun m => sum (fiber w t.bits) (fun s =>
        ((m.color x && (v s && coeff s.labels m.labels)) && coeff m.labels t.labels))) := by
      apply sum_congr
      intro m hm
      unfold transform
      rw [mem_fiber.mp hm, sum_and_right, sum_and_left]
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro s _
      rw [weightedCoefficient, ← sum_fiber t.bits, ← sum_and_left]
      apply sum_congr
      intro m hm
      have valid : m.labels ∈ labelings (closedComponents (rows w t.bits)) := by
        rw [← mem_fiber.mp hm]
        exact m.valid
      rw [gate_color _ hc hx valid]
      simp only [State.color, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-- The extra-circle correction in positive stabilization can lower the
old quantum filtration by at most two. -/
theorem multiplyAt_filtration {w : BraidWord n} {x : Vertex} {q : Int} {v : Vector (State w)}
    (grid : x ∈ closedVertices n w.length) (support : quantumFiltered q v) :
    quantumFiltered (q - 2) (multiplyAt x v) := by
  intro t below
  have hx : x ∈ closedVertices n (rows w t.bits).length := by simpa [rows] using grid
  obtain ⟨tracked,hc,member,_⟩ := closedComponents_unique_block (rows w t.bits) hx
  rw [multiplyAt_coefficients hc member, ← sum_false (fiber w t.bits)]
  apply sum_congr
  intro s hm
  let rs := rows w t.bits
  by_cases nonzero : weightedCoefficient tracked (closedComponents rs) s.labels t.labels = true
  · have hs : s.labels ∈ labelings (closedComponents rs) := by
      change s.labels ∈ labelings (closedComponents (rows w t.bits))
      rw [← mem_fiber.mp hm]
      exact s.valid
    have degree := weighted_degree tracked (closedComponents rs) (closedComponents_nodup rs) hs t.valid nonzero
    have allowance' : allowance tracked (closedComponents rs) = 2 := by simp [allowance,rs,hc]
    rw [allowance'] at degree
    have change : s.bidegree.2 ≤ t.bidegree.2 + 2 := by
      have same : s.height = t.height := congrArg codeHeight (mem_fiber.mp hm)
      change quantumShift w s.height + labelDegree s.labels ≤ quantumShift w t.height + labelDegree t.labels + 2
      rw [same]
      omega
    have small : s.bidegree.2 < q := by omega
    rw [support s small, Bool.false_and]
  · rw [Bool.eq_false_iff.mpr nonzero, Bool.and_false]

end Jones.Khovanov.BarNatanConjugation
