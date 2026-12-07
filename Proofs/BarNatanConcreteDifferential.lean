import Proofs.BarNatanConcreteSaddles

/-!
# Linear extensions of the Bar–Natan edge coefficients

This compares the edge formulas on the same finite basis as the
ordinary differential. It records the grading of the correction before
any homology comparison in the ordinary circle basis.
-/

namespace Jones.Khovanov.BarNatanConcreteSaddles

open ConcreteCube BarNatanColoring BarNatan Pivot Linearization
open FourTailFaces (saddleRule)

variable {n : Nat} {word : BraidWord n}

def edgeCoefficient (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) : Bool :=
  !s.bits i && ((List.finRange word.length).all fun j => t.bits j == raise s.bits i j) &&
    localCoefficient rule i s t

theorem edgeCoefficient_iff (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) :
    edgeCoefficient rule i s t = true ↔ s.bits i = false ∧ t.bits = raise s.bits i ∧
      localCoefficient rule i s t = true := by
  simp [edgeCoefficient, List.all_eq_true, funext_iff, and_assoc]

private theorem ordinary_edgeCoefficient (i : Fin word.length) (s t : State word) :
    edgeCoefficient saddleRule i s t = coefficient (edge i s) t := by
  have ordinary : edgeCoefficient saddleRule i s t = (edge i s).contains t := by
    apply Bool.eq_iff_iff.mpr
    rw [edgeCoefficient_iff, List.contains_iff_mem, mem_edge_iff]
    rfl
  rw [ordinary, coefficient_count]
  by_cases hm : t ∈ edge i s
  · simp [hm, (edge_nodup i s).count_of_mem hm]
  · simp [hm, List.count_eq_zero_of_not_mem hm]

theorem deformed_edgeCoefficient (i : Fin word.length) (s t : State word) :
    edgeCoefficient deformedRule i s t =
      (edgeCoefficient saddleRule i s t ^^ edgeCoefficient correctionRule i s t) := by
  unfold edgeCoefficient localCoefficient SaddleEnumeration.allowedWith
  rw [deformedRule_expansion, Bool.and_xor_distrib_right, Bool.and_xor_distrib_left]

private theorem idempotent_edgeCoefficient (i : Fin word.length) (s t : State word) :
    edgeCoefficient idempotentRule i s t = (downFlag t i && (s == setState t i false)) := by
  apply Bool.eq_iff_iff.mpr
  rw [edgeCoefficient_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨enabled, raised, h⟩
    obtain ⟨freeCrossing, eq⟩ := (idempotent_iff i s t enabled raised).mp h
    rw [eq, downFlag_set_at _ _ _ freeCrossing, setState_twice, ← enabled, setState_current]
    exact ⟨rfl, rfl⟩
  · rintro ⟨down, rfl⟩
    obtain ⟨up, freeCrossing⟩ := Bool.and_eq_true_iff.mp down
    have enabled := setState_bits_at t i false freeCrossing
    have raised : t.bits = raise (setState t i false).bits i := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [raise_same, up]
      · rw [raise_other _ hj, setState_bits_other _ _ hj]
    refine ⟨enabled, raised, (idempotent_iff i _ _ enabled raised).mpr ⟨?_, ?_⟩⟩
    · simpa using freeCrossing
    · rw [setState_twice, ← up, setState_current]

/-- Linearize a homogeneous choice of local rule over the reference
finite enumeration of enhanced states. -/
def extendWith (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (v : Vector (State word)) (t : State word) : Bool :=
  sum (states word) fun s => sum (List.finRange word.length) fun i => v s && edgeCoefficient rule i s t

/-- Read one basis coefficient directly from the local edges incident
to its source. -/
theorem extendWith_basis_coefficient (rule : Bool → Bool → Bool → Bool → Bool → Bool) (s t : State word) :
    extendWith rule (fun a => s == a) t = sum (List.finRange word.length) (fun i => edgeCoefficient rule i s t) := by
  unfold extendWith
  calc
    _ = sum (states word) (fun a => (s == a) && sum (List.finRange word.length) (fun i => edgeCoefficient rule i a t)) := by
      apply sum_congr
      intro a _
      rw [sum_and_left]
    _ = _ := sum_delta _ (states_nodup word) s (mem_states s) _

theorem extendWith_ordinary (v : Vector (State word)) :
    extendWith saddleRule v = extend (states word) (cubeSteps word).differential v := by
  funext t
  unfold extendWith extend
  apply sum_congr
  intro s _
  rw [sum_and_left]
  congr 1
  simp only [ordinary_edgeCoefficient, coefficient, CubeDifferential.CubeSteps.differential,
    sum_flatMap]
  rfl

theorem extendWith_idempotent (v : Vector (State word)) :
    extendWith idempotentRule v = differential v := by
  funext t
  unfold extendWith differential
  rw [sum_swap]
  apply sum_congr
  intro i _
  simp only [idempotent_edgeCoefficient]
  calc
    _ = sum (states word) (fun s => downFlag t i &&
        (coefficient [setState t i false] s && v s)) := by
      apply sum_congr
      intro s _
      apply Bool.eq_iff_iff.mpr
      simp only [coefficient, sum_cons, sum_nil, Bool.xor_false, Bool.and_eq_true, beq_iff_eq]
      grind
    _ = (downFlag t i && v (setState t i false)) := by
      rw [sum_and_left, sum_coefficient _ (states_nodup word) mem_states]
      simp

/-- The deformation in the ordinary circle basis is the existing
ordinary differential plus the bidegree `(1, 2)` correction. -/
theorem extendWith_deformed (v : Vector (State word)) :
    extendWith deformedRule v = add (extend (states word) (cubeSteps word).differential v)
      (extendWith correctionRule v) := by
  rw [← extendWith_ordinary]
  funext t
  simp only [extendWith, add, deformed_edgeCoefficient, Bool.and_xor_distrib_left, sum_xor]

theorem correction_supported {v : Vector (State word)} {p q : Int}
    (support : supportedIn State.bidegree (p,q) v) :
    supportedIn State.bidegree (p+1,q+2) (extendWith correctionRule v) := by
  intro t outside
  unfold extendWith
  rw [sum_congr (g := fun _ => false), sum_false]
  intro s _
  rw [sum_congr (g := fun _ => false), sum_false]
  intro i _
  by_cases degree : s.bidegree = (p,q)
  · have zero : edgeCoefficient correctionRule i s t = false := by
      apply Bool.eq_false_iff.mpr
      intro nonzero
      obtain ⟨enabled, raised, coeff⟩ := (edgeCoefficient_iff correctionRule i s t).mp nonzero
      have shifted := correction_bidegree i s t enabled raised coeff
      rw [degree] at shifted
      exact outside shifted
    simp [zero]
  · simp [support s degree]

end Jones.Khovanov.BarNatanConcreteSaddles
