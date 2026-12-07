import Proofs.KhovanovTangleModuleCone
import Proofs.KhovanovReduction

/-! Bigraded constraints from the rational Bar–Natan multiplication
cones, with the comparison to a braid table supplied separately. -/

namespace Jones.Khovanov.TangleModule

local infix:50 " ~ " => List.Perm

variable {m : Nat} {powers : Fin m → Nat}

/-- The source of a cyclic summand's pair in the reduced table. -/
def birthDegree (exponent : Nat) (death : Int × Int) : Int × Int :=
  (death.1 - 1, death.2 - 2 * (exponent : Int))

def reducedDegreeBlock (exponent : Nat) (death : Int × Int) : List (Int × Int) :=
  [birthDegree exponent death, death]

/-- The structured form of the reduced cone table. The free generator
contributes one slot and each cyclic summand contributes a pair. -/
def reducedDegreeTable (powers : Fin m → Nat) (degrees : SummandDegrees m) : BigradedBasis :=
  degrees.free :: (List.finRange m).flatMap (fun i => reducedDegreeBlock (powers i) (degrees.torsion i))

private theorem one_cyclicDegreeBlock {p : Nat} (positive : 0 < p) (degree : Int × Int) :
    cyclicDegreeBlock p 1 degree = reducedDegreeBlock p degree := by
  rw [cyclicDegreeBlock_eq, Nat.min_eq_left positive, show List.range 1 = [0] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.add_zero, reducedDegreeBlock]
  have born : sourceDegree 1 (powerDegree degree (p-1)) = birthDegree p degree := by
    refine Prod.ext rfl ?_
    simp only [sourceDegree, powerDegree, shiftQuantum, birthDegree]
    omega
  rw [born]
  have atZero : powerDegree degree 0 = degree := Prod.ext rfl (by simp [powerDegree, shiftQuantum])
  rw [atZero]

/-- The computed reduced cone table agrees, with multiplicities, with
the free class and the endpoint pair of each cyclic summand. -/
theorem coneDegreeTable_one_perm (degrees : SummandDegrees m) (positive : ∀ i, 0 < powers i) :
    (coneDegreeTable powers degrees 1).Perm (reducedDegreeTable powers degrees) := by
  have blocks := coneDegreeTable_perm_blocks (powers := powers) degrees 1
  suffices paired : freeDegreeBlock 1 degrees.free ++ (List.finRange m).flatMap
      (fun i => cyclicDegreeBlock (powers i) 1 (degrees.torsion i)) = reducedDegreeTable powers degrees by
    rwa [paired] at blocks
  have free : freeDegreeBlock 1 degrees.free = [degrees.free] := by
    simp only [freeDegreeBlock, List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, Fin.val_zero]
    have atZero : powerDegree degrees.free 0 = degrees.free := Prod.ext rfl (by simp [powerDegree, shiftQuantum])
    rw [atZero]
  simp [free, reducedDegreeTable, one_cyclicDegreeBlock (positive _)]

/-- The two marked shifts of a reduced bidegree table. -/
def doubledDegrees (table : BigradedBasis) : BigradedBasis :=
  table.map (shiftQuantum 1) ++ table.map (shiftQuantum (-1))

private theorem doubledDegrees_append_perm (a b : BigradedBasis) :
    (doubledDegrees (a ++ b)).Perm (doubledDegrees a ++ doubledDegrees b) := by
  simp only [doubledDegrees, List.map_append]
  exact perm_interchange_middle _ _ _ _

private theorem doubledDegrees_flatMap_perm {α : Type} (ls : List α) (f : α → BigradedBasis) :
    (doubledDegrees (ls.flatMap f)).Perm (ls.flatMap fun i => doubledDegrees (f i)) := by
  simp only [doubledDegrees, List.map_flatMap]
  exact flatMap_append_blocks _ _ _

private theorem doubledDegrees_perm {a b : BigradedBasis} (h : a.Perm b) :
    (doubledDegrees a).Perm (doubledDegrees b) := (h.map _).append (h.map _)

/-- The unreduced normalization gives the receiving copy a quantum
shift of +1. -/
def unreducedConeDegreeTable (powers : Fin m → Nat) (degrees : SummandDegrees m) : BigradedBasis :=
  (coneDegreeTable powers degrees 2).map (shiftQuantum 1)

private def exponentOneDeficitBlock (p : Nat) (death : Int × Int) : BigradedBasis :=
  if p = 1 then [shiftQuantum 1 (birthDegree p death), shiftQuantum (-1) death] else []

/-- Each exponent-one summand removes a pair in adjacent homological
degrees at a common quantum degree. -/
def exponentOneDeficit (powers : Fin m → Nat) (degrees : SummandDegrees m) : BigradedBasis :=
  (List.finRange m).flatMap (fun i => exponentOneDeficitBlock (powers i) (degrees.torsion i))

private theorem free_two (degree : Int × Int) :
    (freeDegreeBlock 2 degree).map (shiftQuantum 1) = doubledDegrees [degree] := by
  rw [freeDegreeBlock_eq, show List.range 2 = [0,1] from rfl]
  rcases degree with ⟨i,q⟩
  simp [doubledDegrees, powerDegree, shiftQuantum]
  omega

private theorem shifted_powerDegree (k : Nat) (degree : Int × Int) :
    shiftQuantum 1 (powerDegree degree k) = shiftQuantum (1 - 2 * (k : Int)) degree := by
  refine Prod.ext rfl ?_
  simp only [powerDegree, shiftQuantum]
  omega

private theorem shifted_sourceDegree_of_large {p : Nat} (large : 2 ≤ p) (k : Nat) (degree : Int × Int) :
    shiftQuantum 1 (sourceDegree 2 (powerDegree degree (p-2+k))) =
      shiftQuantum (1 - 2 * (k : Int)) (birthDegree p degree) := by
  refine Prod.ext rfl ?_
  simp only [sourceDegree, powerDegree, shiftQuantum, birthDegree]
  omega

private theorem two_cyclic_deficit {p : Nat} (positive : 0 < p) (degree : Int × Int) :
    ((cyclicDegreeBlock p 2 degree).map (shiftQuantum 1) ++ exponentOneDeficitBlock p degree).Perm
      (doubledDegrees (reducedDegreeBlock p degree)) := by
  rw [cyclicDegreeBlock_eq]
  by_cases one : p = 1
  · subst p
    have source : shiftQuantum 1 (sourceDegree 2 (powerDegree degree 0)) =
        shiftQuantum (-1) (birthDegree 1 degree) := by
      refine Prod.ext rfl ?_
      simp only [sourceDegree, powerDegree, shiftQuantum, birthDegree]
      omega
    simp only [show min 2 1 = 1 from rfl, show List.range 1 = [0] from rfl, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, show (1 : Nat) - 2 + 0 = 0 from rfl, source,
      shifted_powerDegree, show (1 : Int) - 2 * ((0 : Nat) : Int) = 1 from rfl, exponentOneDeficitBlock,
      ↓reduceIte, doubledDegrees, reducedDegreeBlock]
    exact ((List.Perm.swap _ _ _).cons _).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  · have large : 2 ≤ p := by omega
    rw [Nat.min_eq_left large, show List.range 2 = [0,1] from rfl]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      shifted_sourceDegree_of_large large, shifted_powerDegree, exponentOneDeficitBlock, one, ↓reduceIte,
      List.append_nil, doubledDegrees, reducedDegreeBlock, show (1 : Int) - 2 * ((0 : Nat) : Int) = 1 from rfl,
      show (1 : Int) - 2 * ((1 : Nat) : Int) = -1 from rfl]
    exact (List.Perm.swap _ _ _).cons _

private theorem flatMap_preserves_block_perm {α β : Type} (ls : List α) (f g : α → List β)
    (h : ∀ i, (f i).Perm (g i)) : (ls.flatMap f).Perm (ls.flatMap g) := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons i rest ih => exact (h i).append ih

/-- The unreduced cone differs from the doubled reduced table by
exactly the endpoint pairs removed by exponent-one summands. -/
theorem unreducedConeDegreeTable_deficit (degrees : SummandDegrees m) (positive : ∀ i, 0 < powers i) :
    (unreducedConeDegreeTable powers degrees ++ exponentOneDeficit powers degrees).Perm
      (doubledDegrees (coneDegreeTable powers degrees 1)) := by
  let ls := List.finRange m
  let two (i : Fin m) := (cyclicDegreeBlock (powers i) 2 (degrees.torsion i)).map (shiftQuantum 1)
  let missed (i : Fin m) := exponentOneDeficitBlock (powers i) (degrees.torsion i)
  let one (i : Fin m) := reducedDegreeBlock (powers i) (degrees.torsion i)
  let free := doubledDegrees [degrees.free]
  have split : (unreducedConeDegreeTable powers degrees).Perm (free ++ ls.flatMap two) := by
    have h := (coneDegreeTable_perm_blocks (powers := powers) degrees 2).map (shiftQuantum 1)
    simpa only [unreducedConeDegreeTable, List.map_append, List.map_flatMap, free_two, free, ls, two] using h
  have pairs := flatMap_preserves_block_perm ls (fun i => two i ++ missed i)
    (fun i => doubledDegrees (one i)) (fun i => two_cyclic_deficit (positive i) (degrees.torsion i))
  calc
    _ ~ (free ++ ls.flatMap two) ++ ls.flatMap missed := split.append_right _
    _ ~ free ++ ls.flatMap (fun i => two i ++ missed i) := by
      rw [List.append_assoc]
      exact (flatMap_append_blocks _ _ _).append_left _
    _ ~ free ++ ls.flatMap (fun i => doubledDegrees (one i)) := pairs.append_left _
    _ ~ free ++ doubledDegrees (ls.flatMap one) := (doubledDegrees_flatMap_perm ls one).symm.append_left _
    _ ~ doubledDegrees (reducedDegreeTable powers degrees) := (doubledDegrees_append_perm [_] _).symm
    _ ~ _ := doubledDegrees_perm (coneDegreeTable_one_perm degrees positive).symm

/-- When all cyclic exponents are at least two, the unreduced table
consists of the two shifted reduced tables. -/
theorem unreducedConeDegreeTable_doubled (degrees : SummandDegrees m) (large : ∀ i, 2 ≤ powers i) :
    (unreducedConeDegreeTable powers degrees).Perm (doubledDegrees (coneDegreeTable powers degrees 1)) := by
  have deficit := unreducedConeDegreeTable_deficit (powers := powers) degrees
    (fun i => Nat.lt_of_lt_of_le (by decide : 0 < 2) (large i))
  have empty : exponentOneDeficit powers degrees = [] := by
    unfold exponentOneDeficit
    have noFirst (i : Fin m) : exponentOneDeficitBlock (powers i) (degrees.torsion i) = [] := by
      have ne : powers i ≠ 1 := by
        intro eq
        have bound := large i
        omega
      simp [exponentOneDeficitBlock, ne]
    simp [noFirst]
  simpa only [empty, List.append_nil] using deficit

/-- Both endpoints of each exponent pair occur in the compared braid
table. The diagonal spread bounds its exponent. -/
theorem exponent_bound_of_braid_table (b : Braid) (degrees : SummandDegrees m)
    (positive : ∀ i, 0 < powers i)
    (model : (coneDegreeTable powers degrees 1).Perm (Reduction.homologyDegrees b))
    (low width : Int)
    (narrow : ∀ p ∈ Reduction.homologyDegrees b, low ≤ p.2 - 2 * p.1 ∧ p.2 - 2 * p.1 ≤ low + width)
    (i : Fin m) : 2 * (powers i : Int) ≤ width + 2 := by
  have table := (coneDegreeTable_one_perm degrees positive).symm.trans model
  have present {p : Int × Int} (hp : p ∈ reducedDegreeBlock (powers i) (degrees.torsion i)) :
      p ∈ Reduction.homologyDegrees b := table.mem_iff.mp
    (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
  have birth := narrow (birthDegree (powers i) (degrees.torsion i)) (present (by simp [reducedDegreeBlock]))
  have death := narrow (degrees.torsion i) (present (by simp [reducedDegreeBlock]))
  change low ≤ (birthDegree (powers i) (degrees.torsion i)).2 -
      2 * (birthDegree (powers i) (degrees.torsion i)).1 ∧ _ at birth
  change low ≤ (degrees.torsion i).2 - 2 * (degrees.torsion i).1 ∧ _ at death
  simp only [birthDegree] at birth
  omega

private theorem exponents_at_small_cone_rank (positive : ∀ i, 0 < powers i)
    (small : coneRank powers 1 ≤ 5) (unreducedRank : 10 ≤ coneRank powers 2) :
    m = 2 ∧ ∀ i, 2 ≤ powers i := by
  have balance := coneRank_two_balance positive
  have rank := coneRank_one positive
  have none : (List.ofFn powers).count 1 = 0 := by omega
  refine ⟨by omega, fun i => ?_⟩
  have listed : powers i ∈ List.ofFn powers := List.mem_ofFn.mpr ⟨i, rfl⟩
  have notOne : powers i ≠ 1 := fun eq => (List.count_eq_zero.mp none) (eq ▸ listed)
  have pos := positive i
  omega

private theorem coneRank_one_of_braid_table (b : Braid) (degrees : SummandDegrees m)
    (model : (coneDegreeTable powers degrees 1).Perm (Reduction.homologyDegrees b)) :
    coneRank powers 1 = (Reduction.homologyDegrees b).length := by
  simpa only [coneRank, coneDegreeTable, List.length_map] using model.length_eq

/-- At the rank-five bound, comparing the reduced cone with the braid
normal form determines the normalized unreduced cone table. -/
theorem unreducedConeDegreeTable_of_small_braid_table (b : Braid) (degrees : SummandDegrees m)
    (positive : ∀ i, 0 < powers i)
    (model : (coneDegreeTable powers degrees 1).Perm (Reduction.homologyDegrees b))
    (small : (Reduction.homologyDegrees b).length ≤ 5) (unreducedRank : 10 ≤ coneRank powers 2) :
    (unreducedConeDegreeTable powers degrees).Perm (doubledDegrees (Reduction.homologyDegrees b)) := by
  have cap : coneRank powers 1 ≤ 5 := by rwa [coneRank_one_of_braid_table b degrees model]
  have large := (exponents_at_small_cone_rank positive cap unreducedRank).2
  exact (unreducedConeDegreeTable_doubled degrees large).trans (doubledDegrees_perm model)

/-- A rank-five candidate with unreduced cone rank at least ten has
exactly two cyclic summands, with both exponents bounded by the
measured width of the concrete reduced table. -/
theorem exponent_profile_of_small_braid_table (b : Braid) (degrees : SummandDegrees m)
    (positive : ∀ i, 0 < powers i)
    (model : (coneDegreeTable powers degrees 1).Perm (Reduction.homologyDegrees b))
    (small : (Reduction.homologyDegrees b).length ≤ 5) (unreducedRank : 10 ≤ coneRank powers 2)
    (low width : Int)
    (narrow : ∀ p ∈ Reduction.homologyDegrees b, low ≤ p.2 - 2 * p.1 ∧ p.2 - 2 * p.1 ≤ low + width) :
    m = 2 ∧ ∀ i, 2 ≤ powers i ∧ 2 * (powers i : Int) ≤ width + 2 := by
  have cap : coneRank powers 1 ≤ 5 := by rwa [coneRank_one_of_braid_table b degrees model]
  obtain ⟨two, large⟩ := exponents_at_small_cone_rank positive cap unreducedRank
  exact ⟨two, fun i => ⟨large i, exponent_bound_of_braid_table b degrees positive model low width narrow i⟩⟩

end Jones.Khovanov.TangleModule
