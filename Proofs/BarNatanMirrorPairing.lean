import Proofs.BarNatanMirrorCube
import Proofs.BarNatanDualTensor
import Proofs.BarNatanFilteredComplex

/-! The monomial pairing is filtered and identifies each mirror differential with the dual. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube ComponentGraph ResolutionComponents ChainBasis Linearization Pivot
open BarNatanConjugation
open BarNatanBasisChange (changeCube changeCube_add changeCube_involutive)

/-- The coordinate pairing on a finite basis. -/
def dot (nodes : List α) (v z : Vector α) : Bool := sum nodes (fun s => v s && z s)

def matrixApply (nodes : List α) (matrix : α → α → Bool) (v : Vector α) (t : α) : Bool :=
  sum nodes (fun s => v s && matrix s t)

private theorem sum_eq_false_of {nodes : List α} {f : α → Bool} (h : ∀ a ∈ nodes, f a = false) :
    sum nodes f = false := (sum_congr h).trans (sum_false nodes)

@[simp] theorem dot_zero_left (nodes : List α) (v : Vector α) : dot nodes zero v = false := by
  simp [dot,zero]

@[simp] theorem dot_zero_right (nodes : List α) (v : Vector α) : dot nodes v zero = false := by
  simp [dot,zero]

theorem dot_add_left (nodes : List α) (u v z : Vector α) :
    dot nodes (add u v) z = (dot nodes u z ^^ dot nodes v z) := by
  simp only [dot, add, Bool.and_xor_distrib_right, sum_xor]

theorem dot_add_right (nodes : List α) (u v z : Vector α) :
    dot nodes u (add v z) = (dot nodes u v ^^ dot nodes u z) := by
  simp only [dot, add, Bool.and_xor_distrib_left, sum_xor]

theorem dot_matrix (nodes : List α) (a : α → α → Bool) (v z : Vector α) :
    dot nodes (matrixApply nodes a v) z = dot nodes v (matrixApply nodes (fun t s => a s t) z) := by
  unfold dot matrixApply
  simp only [← sum_and_left, ← sum_and_right]
  rw [sum_swap]
  apply sum_congr
  intro s _
  apply sum_congr
  intro t _
  simp only [Bool.and_assoc, Bool.and_comm (a s t)]

private theorem matrix_product (nodes : List α) (a b : α → α → Bool) (v : Vector α) :
    matrixApply nodes b (matrixApply nodes a v) =
      matrixApply nodes (fun s t => sum nodes (fun m => a s m && b m t)) v := by
  funext t
  unfold matrixApply
  simp only [← sum_and_left, ← sum_and_right]
  rw [sum_swap]
  apply sum_congr
  intro s _
  exact sum_congr (fun _ _ => Bool.and_assoc _ _ _)

@[simp] theorem dot_basis [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    {s : α} (member : s ∈ nodes) (v : Vector α) : dot nodes (basis s) v = v s := by
  unfold dot
  rw [← sum_delta nodes nd s member v]
  apply sum_congr
  intro t _
  have h : basis s t = (s == t) := by
    apply Bool.eq_iff_iff.mpr
    simp [basis]
  rw [h]

variable {n : Nat} {w : BraidWord n}

private abbrev coeff := BarNatanBasisChange.coefficient

noncomputable def tensorMatrix (s t : State w) : Bool := by
  classical
  exact decide (s.bits = t.bits) && coeff s.labels t.labels

private theorem mirror_matrix (s t : State w) : tensorMatrix (mirrorState s) (mirrorState t) = tensorMatrix s t := by
  classical
  have cmp : ((mirrorState s).bits = (mirrorState t).bits) ↔ s.bits = t.bits :=
    ⟨fun h => by simpa using congrArg (unmirrorBits w) h, fun h => congrArg (mirrorBits w) h⟩
  simp only [tensorMatrix, cmp, mirrorState_labels]

private theorem changeCube_matrix (v : Vector (State w)) :
    changeCube v = matrixApply (states w) tensorMatrix v := by
  classical
  funext t
  rw [changeCube_eq_transform]
  unfold transform matrixApply tensorMatrix
  rw [← sum_states_at t.bits (fun s => v s && coeff s.labels t.labels)]
  apply sum_congr
  intro s _
  simp only [Bool.and_left_comm (decide (s.bits = t.bits))]

private def pull (z : Vector (State (mirrorWord w))) : Vector (State w) := z ∘ mirrorState

private def push (v : Vector (State w)) : Vector (State (mirrorWord w)) := v ∘ unmirrorState

@[simp] private theorem pull_push (v : Vector (State w)) : pull (push v) = v := by
  funext s
  simp [pull, push]

private theorem pull_injective : Function.Injective (pull (w := w)) := by
  intro a b eq
  funext t
  simpa [pull] using congrFun eq (unmirrorState t)

private theorem mirror_change (z : Vector (State (mirrorWord w))) : pull (changeCube z) = changeCube (pull z) := by
  rw [changeCube_matrix, changeCube_matrix]
  funext t
  change sum (states (mirrorWord w)) (fun s => z s && tensorMatrix s (mirrorState t)) = _
  rw [sum_mirror]
  apply sum_congr
  intro s _
  rw [mirror_matrix]
  rfl

private theorem mirror_apply (z : Vector (State (mirrorWord w))) :
    pull (BarNatan.differential z) = matrixApply (states w) (fun t s => idempotentMatrix s t) (pull z) := by
  funext t
  change BarNatan.differential z (mirrorState t) = _
  rw [idempotent_apply, sum_mirror]
  apply sum_congr
  intro s _
  rw [mirror_idempotentMatrix]
  rfl

/-- Pair the monomial cochains by first changing to the common idempotents. -/
def monomialPair (v : Vector (State w)) (z : Vector (State (mirrorWord w))) : Bool :=
  dot (states w) (changeCube v) (pull (changeCube z))

private theorem changeCube_zero : changeCube (zero : Vector (State w)) = zero := by
  rw [changeCube_matrix]
  funext s
  simp [matrixApply,zero]

@[simp] theorem monomialPair_zero_left (z : Vector (State (mirrorWord w))) :
    monomialPair zero z = false := by simp [monomialPair, changeCube_zero]

@[simp] theorem monomialPair_zero_right (v : Vector (State w)) :
    monomialPair v zero = false := by simp [monomialPair, changeCube_zero, pull, zero, dot]

theorem monomialPair_add_left (u v : Vector (State w)) (z : Vector (State (mirrorWord w))) :
    monomialPair (add u v) z = (monomialPair u z ^^ monomialPair v z) := by
  rw [monomialPair, changeCube_add, dot_add_left]
  rfl

theorem monomialPair_add_right (v : Vector (State w)) (y z : Vector (State (mirrorWord w))) :
    monomialPair v (add y z) = (monomialPair v y ^^ monomialPair v z) := by
  rw [monomialPair, changeCube_add]
  exact dot_add_right _ _ _ _

/-- The two filtered braid differentials are adjoint for the monomial pairing. -/
theorem monomialPair_differential (v : Vector (State w)) (z : Vector (State (mirrorWord w))) :
    monomialPair ((monomialComplex w).d v) z = monomialPair v ((monomialComplex (mirrorWord w)).d z) := by
  change monomialPair (BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.deformedRule v) z =
    monomialPair v (BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.deformedRule z)
  unfold monomialPair
  rw [intertwines_differential, intertwines_differential, mirror_apply]
  have applyEq : BarNatan.differential (changeCube v) = matrixApply (states w) idempotentMatrix (changeCube v) :=
    funext (idempotent_apply (changeCube v))
  rw [applyEq, dot_matrix]

private noncomputable def gramMatrix (inverse : Bool) (s t : State w) : Bool :=
  sum (states w) (fun m =>
    if inverse then tensorMatrix m s && tensorMatrix m t else tensorMatrix s m && tensorMatrix t m)

private theorem gramMatrix_same (inverse : Bool) {s t : State w} (bits : s.bits = t.bits) :
    gramMatrix inverse s t = BarNatanBasisChange.gram inverse (closedComponents (rows w t.bits)) s.labels t.labels := by
  classical
  unfold gramMatrix BarNatanBasisChange.gram
  rw [← sum_fiber t.bits, ← sum_states_at t.bits]
  apply sum_congr
  intro m _
  by_cases eq : m.bits = t.bits
  · cases inverse <;> simp [tensorMatrix, bits, eq, BarNatanBasisChange.gramTerm]
  · have ne : t.bits ≠ m.bits := Ne.symm eq
    cases inverse <;> simp [tensorMatrix, bits, eq, ne]

private theorem gramMatrix_different (inverse : Bool) {s t : State w} (bits : s.bits ≠ t.bits) :
    gramMatrix inverse s t = false := by
  classical
  unfold gramMatrix
  rw [← sum_false (states w)]
  apply sum_congr
  intro m _
  by_cases eq : m.bits = t.bits
  · cases inverse <;> simp [tensorMatrix, eq, bits, Ne.symm bits]
  · have ne : t.bits ≠ m.bits := Ne.symm eq
    cases inverse <;> simp [tensorMatrix, eq, ne]

private theorem gramMatrix_quantum (inverse : Bool) {s t : State w} (h : gramMatrix inverse s t = true) :
    if inverse then 0 ≤ s.bidegree.2 + (mirrorState t).bidegree.2
    else s.bidegree.2 + (mirrorState t).bidegree.2 ≤ 0 := by
  have bits : s.bits = t.bits := Classical.byContradiction fun ne =>
    Bool.false_ne_true ((gramMatrix_different inverse ne).symm.trans h)
  have valid : s.labels ∈ labelings (closedComponents (rows w t.bits)) := bits ▸ s.valid
  rw [gramMatrix_same inverse bits] at h
  have weight := BarNatanBasisChange.gram_weight _ valid t.valid h
  have height : s.height = t.height := congrArg codeHeight bits
  have q : s.bidegree.2 + (mirrorState t).bidegree.2 = labelDegree s.labels + labelDegree t.labels := by
    rw [quantum_mirror]
    change quantumShift w s.height + labelDegree s.labels + (-quantumShift w t.height + labelDegree t.labels) = _
    rw [height]
    omega
  rw [q]
  exact weight

private noncomputable def gramApply (inverse : Bool) (v : Vector (State w)) : Vector (State w) :=
  matrixApply (states w) (gramMatrix inverse) v

private theorem gramApply_forward (v : Vector (State w)) :
    gramApply false v = matrixApply (states w) (fun t s => tensorMatrix s t) (changeCube v) := by
  rw [changeCube_matrix, matrix_product]
  rfl

private theorem gramApply_inverse (v : Vector (State w)) :
    gramApply true v = changeCube (matrixApply (states w) (fun t s => tensorMatrix s t) v) := by
  rw [changeCube_matrix, matrix_product]
  rfl

/-- Cochains in strictly positive total quantum filtration pair to zero. -/
theorem monomialPair_above {r q : Int} {v : Vector (State w)} {z : Vector (State (mirrorWord w))}
    (hv : quantumFiltered q v) (hz : quantumFiltered r z) (positive : 0 < q + r) :
    monomialPair v z = false := by
  unfold monomialPair
  rw [mirror_change, changeCube_matrix (pull z), ← dot_matrix, ← gramApply_forward]
  change sum (states w) (fun t => (sum (states w) (fun s => v s && gramMatrix false s t)) && z (mirrorState t)) = false
  apply sum_eq_false_of
  intro t _
  rw [← sum_and_right]
  apply sum_eq_false_of
  intro s _
  by_cases nonzero : gramMatrix false s t = true
  · have range := gramMatrix_quantum false nonzero
    have below : s.bidegree.2 < q ∨ (mirrorState t).bidegree.2 < r := by
      simp only [Bool.false_eq_true, ite_false] at range
      omega
    rcases below with hs | ht
    · rw [hv s hs, Bool.false_and, Bool.false_and]
    · rw [hz _ ht, Bool.and_false]
  · rw [Bool.eq_false_iff.mpr nonzero, Bool.and_false, Bool.false_and]

/-- Convert a coordinate functional in the ordinary monomial basis to its
representing mirror cochain using the inverse tensor pairing. -/
noncomputable def dualize (a : Vector (State w)) : Vector (State (mirrorWord w)) :=
  push (gramApply true a)

theorem monomialPair_dualize (v a : Vector (State w)) : monomialPair v (dualize a) = dot (states w) v a := by
  unfold monomialPair dualize
  rw [mirror_change, pull_push, gramApply_inverse, changeCube_involutive, ← dot_matrix]
  rw [← changeCube_matrix, changeCube_involutive]

/-- The inverse pairing reverses quantum bounds on the supporting coordinates. -/
theorem dualize_filtration {q : Int} {a : Vector (State w)}
    (bound : ∀ s, q < s.bidegree.2 → a s = false) : quantumFiltered (-q) (dualize a) := by
  intro t below
  let t' := unmirrorState t
  have eq : mirrorState t' = t := mirror_unmirrorState t
  change sum (states w) (fun s => a s && gramMatrix true s t') = false
  rw [← sum_false (states w)]
  apply sum_congr
  intro s _
  by_cases nonzero : gramMatrix true s t' = true
  · have range := gramMatrix_quantum true nonzero
    simp only [ite_true, eq] at range
    exact by rw [bound s (by omega), Bool.false_and]
  · rw [Bool.eq_false_iff.mpr nonzero, Bool.and_false]

theorem monomialPair_right_nonzero {z : Vector (State (mirrorWord w))}
    (evaluation : ∀ v, monomialPair v z = false) : z = zero := by
  apply pull_injective
  have vanish : pull (changeCube z) = zero := by
    funext s
    have h := evaluation (changeCube (basis s))
    rw [monomialPair, changeCube_involutive, dot_basis _ (states_nodup w) (mem_states s)] at h
    exact h
  rw [← changeCube_involutive z, mirror_change, vanish, changeCube_zero]
  rfl

theorem dualize_cycle {a : Vector (State w)}
    (closed : ∀ v, dot (states w) ((monomialComplex w).d v) a = false) :
    (monomialComplex (mirrorWord w)).d (dualize a) = zero := by
  apply monomialPair_right_nonzero
  intro v
  rw [← monomialPair_differential, monomialPair_dualize, closed]

end Jones.Khovanov.MirrorCube
