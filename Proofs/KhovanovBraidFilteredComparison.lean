import Proofs.KhovanovGradedRationalContraction
import Proofs.KhovanovReducedScalars

/-! The concrete signed braid cubes satisfy the algebraic hypotheses
for transfer from quantum-filtered rational perturbations. -/

namespace Jones.Khovanov.RationalFiltration

variable {α : Type}

private theorem sum_zero (basis : List α) : (basis.map (fun _ => (0 : Rat))).sum = 0 := by
  induction basis <;> simp_all [Rat.zero_add]

private theorem sum_add (basis : List α) (f g : α → Rat) :
    (basis.map (fun s => f s + g s)).sum = (basis.map f).sum + (basis.map g).sum := by
  induction basis with
  | nil => exact (Rat.zero_add 0).symm
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem matrix_graded (basis : List α) (grade : α → Int) (d : Linear α) (matrix : α → α → Rat)
    (applyMatrix : ∀ v t, d v t = (basis.map (fun s => v s * matrix s t)).sum)
    (graded : ∀ s t, grade s ≠ grade t → matrix s t = 0) : Graded grade grade d := by
  intro levels v hv t ht
  rw [applyMatrix]
  have vanish (s : α) : v s * matrix s t = 0 := by
    by_cases same : grade s = grade t
    · rw [hv s (fun h => ht (same ▸ h)), Rat.zero_mul]
    · rw [graded s t same, Rat.mul_zero]
  simp [vanish, sum_zero]

/-- A filtered model whose leading term is the prescribed rational
differential. Its independent total homology representatives are the
input from a geometric comparison theorem. -/
structure FilteredComparison (d : Linear α) (grade : α → Int) (rank : Nat) where
  perturbation : Linear α
  raises : Raises grade perturbation
  square : ∀ v, (d.plus perturbation) ((d.plus perturbation) v) = zero
  cycles : Fin rank → Cochain α
  independent : IntegralRank.IndependentRationalCycles (d.plus perturbation).map cycles

theorem FilteredComparison.leading_cycles [DecidableEq α] {d : Linear α} {grade : α → Int} {rank : Nat}
    (m : FilteredComparison d grade rank) (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) (square : ∀ v, d (d v) = zero) (graded : Graded grade grade d) :
    ∃ cycles : Fin rank → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles := by
  obtain ⟨c, preserves⟩ := exists_graded_contraction basis complete nodup grade d square graded
  exact independent_cycles_of_filtered_perturbation basis complete grade d m.perturbation c
    square m.square preserves.preserves m.raises m.cycles m.independent

private theorem raises_of_columns [DecidableEq α] (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) (grade : α → Int) (d : Linear α)
    (strict : ∀ s t, grade t ≤ grade s → d (basisVector s) t = 0) : Raises grade d := by
  intro p v hv t ht
  rw [d.by_columns basis complete nodup]
  have zeroTerm (s : α) : v s * d (basisVector s) t = 0 := by
    by_cases below : grade s < p
    · rw [hv s below, Rat.zero_mul]
    · rw [strict s t (by omega), Rat.mul_zero]
  simp [zeroTerm, sum_zero]

/-- Matrix coefficients verify the filtered-comparison hypothesis. A
total differential that never lowers quantum degree and agrees with
the graded differential on equal degrees differs by a strict raise. -/
def FilteredComparison.ofColumns [DecidableEq α] (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) (grade : α → Int) (ordinary total : Linear α)
    (ordinaryGraded : Graded grade grade ordinary) (totalSquare : ∀ v, total (total v) = zero)
    (neverLowers : ∀ s t, grade t < grade s → total (basisVector s) t = 0)
    (equalDegree : ∀ s t, grade s = grade t → total (basisVector s) t = ordinary (basisVector s) t)
    {rank : Nat} (cycles : Fin rank → Cochain α) (classes : IntegralRank.IndependentRationalCycles total.map cycles) :
    FilteredComparison ordinary grade rank := by
  let perturbation := total.minus ordinary
  have same (v : Cochain α) : (ordinary.plus perturbation) v = total v := by
    funext x
    change ordinary v x + (total v x - ordinary v x) = total v x
    grind
  refine ⟨perturbation, raises_of_columns basis complete nodup grade perturbation ?_,
    fun v => by rw [same, same, totalSquare], cycles, ?_⟩
  · intro s t ht
    change total (basisVector s) t - ordinary (basisVector s) t = 0
    by_cases equal : grade s = grade t
    · rw [equalDegree s t equal, Rat.sub_self]
    · have ordinaryZero := ordinaryGraded (· = grade s) (basisVector s) (fun x hx => by
        have different : x ≠ s := fun eq => hx (congrArg grade eq)
        simp [basisVector, different]) t (fun h => equal h.symm)
      rw [neverLowers s t (by omega), ordinaryZero, Rat.sub_self]
  · have mapEq : (ordinary.plus perturbation).map = total.map := funext same
    rwa [mapEq]

end Jones.Khovanov.RationalFiltration

namespace Jones.Khovanov.UnreducedCube

open RationalFiltration
open ComponentGraph ConcreteCube ResolutionComponents BraidSaddleConnectivity
open CutPermutation Khovanov

variable {n : Nat} {word : BraidWord n}

/-- The quantum degree of an unreduced enhanced state includes the
label on the marked circle. -/
def quantumDegree (s : State word) : Int :=
  quantumShift word s.1.height + circleWeight (orientedRows word s.1.bits) (color s)

theorem edge_preserves_quantum (i : Fin word.length) {s t : State word} (member : t ∈ edge i s) :
    quantumDegree t = quantumDegree s := by
  obtain ⟨enabled, bits, _⟩ := (mem_edge_iff i s t).mp member
  let r := orientedRows word s.1.bits
  let row := atCrossing word s.1.bits i
  have targetRows : orientedRows word t.1.bits = r.set i.val (row.1, !row.2) := by
    rw [bits]
    exact BraidCubeDifferential.rows_raise word s.1.bits i enabled
  have coloredTarget : Coloring (graph (r.set i.val (row.1, !row.2))) (color t) := by
    rw [← targetRows]
    exact colored t
  have weight := (saddle_degree_and_mark r (rowAt_spec word s.1.bits i) (colored s)
    coloredTarget (mem_edge_saddle i member)).1
  change circleWeight (r.set i.val (row.1, !row.2)) (color t) + 1 = circleWeight r (color s) at weight
  rw [← targetRows] at weight
  have height : t.1.height = s.1.height + 1 := by
    change codeHeight t.1.bits = codeHeight s.1.bits + 1
    rw [bits, codeHeight_raise _ _ enabled]
  unfold quantumDegree quantumShift homologicalDegree
  rw [height]
  dsimp [r] at weight
  omega

theorem signedCoefficient_zero_of_no_edge (s t : State word) (absent : ∀ i, t ∉ edge i s) :
    signedCoefficient s t = 0 := by
  have each (i : Fin word.length) : (edge i s).count t = 0 := List.count_eq_zero.mpr (absent i)
  simp [signedCoefficient, each, sum_const_zero]

def rationalLinear (word : BraidWord n) : Linear (State word) where
  map := rationalDifferential
  map_add u v := by
    funext t
    change ((states word).map (fun s => (u s + v s) * (signedCoefficient s t : Rat))).sum = _
    change _ = ((states word).map (fun s => u s * (signedCoefficient s t : Rat))).sum +
      ((states word).map (fun s => v s * (signedCoefficient s t : Rat))).sum
    simp only [Rat.add_mul, RationalFiltration.sum_add]
  map_scale := rationalDifferential_scale

theorem rationalLinear_graded (word : BraidWord n) : Graded quantumDegree quantumDegree (rationalLinear word) := by
  apply matrix_graded (states word) quantumDegree (rationalLinear word) (fun s t => (signedCoefficient s t : Rat))
  · intro v t
    rfl
  · intro s t different
    rw [signedCoefficient_zero_of_no_edge s t (fun i member => different (edge_preserves_quantum i member).symm)]
    rfl

/-- The rank comparison for a filtered perturbation of the concrete
unreduced Khovanov differential. -/
theorem rational_cycles_of_filtered {rank : Nat}
    (m : FilteredComparison (rationalLinear word) quantumDegree rank) :
    ∃ cycles : Fin rank → State word → Rat, IndependentRationalCycles word cycles :=
  m.leading_cycles (states word) mem_states (states_nodup word) rationalDifferential_square
    (rationalLinear_graded word)

def filteredComparison_of_columns (word : BraidWord n) (total : Linear (State word))
    (square : ∀ v, total (total v) = zero)
    (neverLowers : ∀ s t, quantumDegree t < quantumDegree s → total (basisVector s) t = 0)
    (equalDegree : ∀ s t, quantumDegree s = quantumDegree t →
      total (basisVector s) t = rationalDifferential (basisVector s) t)
    {rank : Nat} (cycles : Fin rank → Cochain (State word))
    (classes : IntegralRank.IndependentRationalCycles total.map cycles) :
    FilteredComparison (rationalLinear word) quantumDegree rank :=
  FilteredComparison.ofColumns (states word) mem_states (states_nodup word) quantumDegree
    (rationalLinear word) total (rationalLinear_graded word) square neverLowers equalDegree cycles classes

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.ReducedScalars

open RationalFiltration

variable {n : Nat} {word : BraidWord n}

def quantumDegree (s : State word) := s.bidegree.2

def rationalLinear (word : BraidWord n) : Linear (State word) where
  map := rationalDifferential
  map_add u v := by
    have compatible : includeVector (add u v) = add (includeVector u) (includeVector v) := by
      funext s
      cases h : s.2 <;> simp [includeVector, add, h, Rat.zero_add]
    change (fun t => UnreducedCube.rationalDifferential (includeVector (add u v)) (t, true)) = _
    rw [compatible]
    have linear := (UnreducedCube.rationalLinear word).map_add (includeVector u) (includeVector v)
    exact funext (fun t => congrFun linear (t, true))
  map_scale := rationalDifferential_scale

private theorem marked_matrix (v : State word → Rat) (t : State word) :
    rationalDifferential v t = ((ConcreteCube.states word).map fun s =>
      v s * (UnreducedCube.signedCoefficient (s, true) (t, true) : Rat)).sum := by
  change (((ConcreteCube.states word).flatMap fun s => [(s, false), (s, true)]).map fun s =>
    includeVector v s * (UnreducedCube.signedCoefficient s (t, true) : Rat)).sum = _
  induction ConcreteCube.states word with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons, ih]
    simp [includeVector, Rat.zero_mul, Rat.zero_add]

theorem rationalLinear_graded (word : BraidWord n) : Graded quantumDegree quantumDegree (rationalLinear word) := by
  apply matrix_graded (ConcreteCube.states word) quantumDegree (rationalLinear word)
    (fun s t => (UnreducedCube.signedCoefficient (s, true) (t, true) : Rat)) marked_matrix
  intro s t different
  have noEdge (i : Fin word.length) : (t, true) ∉ UnreducedCube.edge i (s, true) := by
    intro member
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp ((UnreducedCube.marked_edge i s).mem_iff.mp member)
    have same := congrArg Prod.fst eq
    change u = t at same
    subst u
    exact different (ConcreteCube.edge_preserves_quantum_degree i hu).symm
  rw [UnreducedCube.signedCoefficient_zero_of_no_edge _ _ noEdge]
  rfl

/-- The rank comparison for a filtered perturbation of the concrete
reduced Khovanov differential. -/
theorem rational_cycles_of_filtered {rank : Nat}
    (m : FilteredComparison (rationalLinear word) quantumDegree rank) :
    ∃ cycles : Fin rank → State word → Rat, IndependentRationalCycles word cycles :=
  m.leading_cycles (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)
    rationalDifferential_square (rationalLinear_graded word)

def filteredComparison_of_columns (word : BraidWord n) (total : Linear (State word))
    (square : ∀ v, total (total v) = zero)
    (neverLowers : ∀ s t, quantumDegree t < quantumDegree s → total (basisVector s) t = 0)
    (equalDegree : ∀ s t, quantumDegree s = quantumDegree t →
      total (basisVector s) t = rationalDifferential (basisVector s) t)
    {rank : Nat} (cycles : Fin rank → Cochain (State word))
    (classes : IntegralRank.IndependentRationalCycles total.map cycles) :
    FilteredComparison (rationalLinear word) quantumDegree rank :=
  FilteredComparison.ofColumns (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)
    quantumDegree (rationalLinear word) total (rationalLinear_graded word) square neverLowers equalDegree cycles classes

end Jones.Khovanov.ReducedScalars
