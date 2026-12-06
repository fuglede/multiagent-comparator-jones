import Proofs.ClosurePermutation

/-! A one-component closure forces the orbit of column zero to have full size. -/

namespace Jones.ClosurePermutation

/-- Follow a successor for a prescribed number of steps. -/
def iterateFrom (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => iterateFrom f (f x) k

/-- The first `k` visits to an orbit, including the starting point. -/
def orbitPrefix (f : Nat → Nat) (x : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => x :: orbitPrefix f (f x) k

private theorem orbitPrefix_length (f : Nat → Nat) (x k : Nat) :
    (orbitPrefix f x k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [orbitPrefix,ih]

private theorem orbitPrefix_map (f : Nat → Nat) (x k : Nat) :
    (orbitPrefix f x k).map f = orbitPrefix f (f x) k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [orbitPrefix,ih]

private theorem orbitPrefix_append (f : Nat → Nat) (x k : Nat) :
    orbitPrefix f x (k+1) = orbitPrefix f x k ++ [iterateFrom f x k] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change x :: orbitPrefix f (f x) (k+1) = (x :: orbitPrefix f (f x) k) ++ [_]
    rw [ih,List.cons_append]
    rfl

private theorem mem_orbitPrefix (f : Nat → Nat) (x k y : Nat) :
    y ∈ orbitPrefix f x k ↔ ∃ j < k, iterateFrom f x j = y := by
  induction k generalizing x with
  | zero => simp [orbitPrefix]
  | succ k ih =>
    simp only [orbitPrefix,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨j,hj,he⟩)
      · exact ⟨0,by omega,rfl⟩
      · exact ⟨j+1,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      cases j with
      | zero => exact Or.inl he.symm
      | succ j => exact Or.inr ⟨j,by omega,he⟩

private theorem iterateFrom_step (f : Nat → Nat) (x k : Nat) :
    iterateFrom f (f x) k = f (iterateFrom f x k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

private theorem orbitPrefix_nodup_of_no_return (f : Nat → Nat) (inj : Function.Injective f) (x k : Nat)
    (noReturn : ∀ j < k, iterateFrom f x (j+1) ≠ x) : (orbitPrefix f x (k+1)).Nodup := by
  induction k generalizing x with
  | zero => simp [orbitPrefix]
  | succ k ih =>
    rw [orbitPrefix,List.nodup_cons]
    refine ⟨?_,ih (f x) ?_⟩
    · intro seen
      obtain ⟨j,hj,he⟩ := (mem_orbitPrefix f (f x) (k+1) x).mp seen
      exact noReturn j hj he
    · intro j hj he
      rw [iterateFrom_step] at he
      exact noReturn j (by omega) (inj he)

private theorem iterateFrom_follow_valid (indices : List (Fin n)) {x : Nat} (hx : x < n+1) (k : Nat) :
    iterateFrom (follow indices) x k < n+1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (follow_valid indices x hx)

private theorem sameCycle_iterateFrom (indices : List (Fin n)) {x : Nat} (hx : x < n+1) (k : Nat) :
    SameCycle indices x (iterateFrom (follow indices) x k) := by
  induction k generalizing x with
  | zero => exact .refl _
  | succ k ih => exact (sameCycle_follow indices hx).trans (ih (follow_valid indices x hx))

private theorem orbitPrefix_covers (indices : List (Fin n))
    (nodup : (orbitPrefix (follow indices) 0 (n+1)).Nodup) :
    ∀ x, x ∈ orbitPrefix (follow indices) 0 (n+1) ↔ x < n+1 := by
  let visits := orbitPrefix (follow indices) 0 (n+1)
  have bounded (x : Nat) (inVisits : x ∈ visits) : x < n+1 := by
    obtain ⟨j,_,rfl⟩ := (mem_orbitPrefix _ _ _ _).mp inVisits
    exact iterateFrom_follow_valid indices (by omega) j
  refine fun x => ⟨bounded x,?_⟩
  intro hx
  apply Classical.byContradiction
  intro missing
  have small : visits ⊆ (List.range (n+1)).erase x := by
    intro y member
    have distinct : y ≠ x := fun eq => missing (eq ▸ member)
    exact (List.mem_erase_of_ne distinct).mpr (List.mem_range.mpr (bounded y member))
  have length := nodup.length_le_of_subset small
  rw [List.length_erase_of_mem (List.mem_range.mpr hx),List.length_range,orbitPrefix_length] at length
  omega

theorem orbitPrefix_perm_range (indices : List (Fin n))
    (nodup : (orbitPrefix (follow indices) 0 (n+1)).Nodup) :
    (orbitPrefix (follow indices) 0 (n+1)).Perm (List.range (n+1)) :=
  (List.perm_ext_iff_of_nodup nodup List.nodup_range).mpr fun x =>
    (orbitPrefix_covers indices nodup x).trans List.mem_range.symm

private theorem fullOrbit_period (w : List (Fin n)) (one : cycleCount w = 1) (k : Nat)
    (returned : iterateFrom (follow w) 0 (k+1) = 0) : n+1 ≤ k+1 := by
  let f := follow w
  let p := orbitPrefix f 0 (k+1)
  have rotated : p.map f = orbitPrefix f (f 0) k ++ [0] := by
    change iterateFrom f (f 0) k = 0 at returned
    simp only [p,orbitPrefix_map,orbitPrefix_append f (f 0) k,returned]
  have mapMem (c : Nat) : c ∈ p.map f ↔ c ∈ p := by
    rw [rotated]
    change c ∈ orbitPrefix f (f 0) k ++ [0] ↔ c ∈ 0 :: orbitPrefix f (f 0) k
    simp [or_comm]
  have injective : Function.Injective f := by
    intro x y same
    have inverse := congrArg (follow w.reverse) same
    simpa only [f, follow_reverse] using inverse
  have invariant (c : Nat) : f c ∈ p ↔ c ∈ p := by
    rw [← mapMem]
    constructor
    · intro member
      obtain ⟨x,mem,eq⟩ := List.mem_map.mp member
      exact injective eq ▸ mem
    · exact List.mem_map_of_mem
  have visits : List.range (n+1) ⊆ p := by
    intro x bound
    have same := (cycleCount_one_iff w).mp one 0 ⟨x,List.mem_range.mp bound⟩
    exact (same.invariant invariant).mp List.mem_cons_self
  simpa only [List.length_range,p,orbitPrefix_length] using List.nodup_range.length_le_of_subset visits

/-- A closure is one cycle exactly when the first strand visits all columns
without repetition and then returns to zero. -/
theorem fullOrbit_iff_cycleCount_one (indices : List (Fin n)) :
    ((orbitPrefix (follow indices) 0 (n+1)).Nodup ∧ iterateFrom (follow indices) 0 (n+1) = 0) ↔
      cycleCount indices = 1 := by
  let f := follow indices
  constructor
  · intro ⟨nodup,_⟩
    have same (x : Fin (n+1)) : SameCycle indices 0 x.val := by
      obtain ⟨k,_,atStep⟩ := (mem_orbitPrefix _ _ _ _).mp ((orbitPrefix_covers indices nodup x.val).mpr x.isLt)
      rw [← atStep]
      exact sameCycle_iterateFrom indices (by omega) k
    exact (cycleCount_one_iff indices).mpr (fun x y => (same x).symm.trans (same y))
  · intro one
    have inj : Function.Injective f := by
      intro a b eq
      simpa only [f,follow_reverse] using congrArg (follow indices.reverse) eq
    have nodup : (orbitPrefix f 0 (n+1)).Nodup := by
      apply orbitPrefix_nodup_of_no_return f inj
      intro k hk returned
      have lower := fullOrbit_period indices one k returned
      omega
    refine ⟨nodup,?_⟩
    let beforeZero := follow indices.reverse 0
    have valid : beforeZero < n+1 := follow_valid _ _ (by omega)
    have returns : f beforeZero = 0 := by
      simpa [f,beforeZero] using follow_reverse indices.reverse 0
    have hit := List.mem_map.mpr ⟨beforeZero,(orbitPrefix_covers indices nodup beforeZero).mpr valid,returns⟩
    rw [orbitPrefix_map,orbitPrefix_append] at hit
    rcases List.mem_append.mp hit with early | last
    · exact False.elim ((List.nodup_cons.mp nodup).1 early)
    · exact (List.mem_singleton.mp last).symm

/-- The five-column orbit test checks the four possible early returns. -/
def fiveCycleTest (w : List (Fin 4)) : Bool :=
  let step := follow w
  let a := step 0
  let b := step a
  let c := step b
  let d := step c
  a != 0 && b != 0 && c != 0 && d != 0

theorem fiveCycleTest_of_cycleCount_one (w : List (Fin 4)) (one : cycleCount w = 1) :
    fiveCycleTest w = true := by
  have noReturn (k : Nat) (small : k < 4) : iterateFrom (follow w) 0 (k+1) ≠ 0 :=
    fun h => by have bound := fullOrbit_period w one k h; omega
  have a := noReturn 0 (by decide)
  have b := noReturn 1 (by decide)
  have c := noReturn 2 (by decide)
  have d := noReturn 3 (by decide)
  simp only [fiveCycleTest,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨a,b⟩,c⟩,d⟩

end Jones.ClosurePermutation
