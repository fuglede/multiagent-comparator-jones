import Proofs.ClosurePermutation

/-! Test whether a braid closure has one component by following column zero. -/

namespace Jones.ClosurePermutation

private def iterateFrom (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => iterateFrom f (f x) k

private def orbitPrefix (f : Nat → Nat) (x : Nat) : Nat → List Nat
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

private theorem orbitPrefix_getElem (f : Nat → Nat) (x k i : Nat) (valid : i < k) :
    (orbitPrefix f x k)[i]'(by rwa [orbitPrefix_length]) = iterateFrom f x i := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (f x) i (by omega)

private theorem iterateFrom_add (f : Nat → Nat) (x i j : Nat) :
    iterateFrom f x (i+j) = iterateFrom f (iterateFrom f x i) j := by
  induction i generalizing x with
  | zero => simp only [Nat.zero_add,iterateFrom]
  | succ i ih => simpa only [Nat.succ_add, iterateFrom] using ih (f x)

private theorem iterateFrom_injective {f : Nat → Nat} (inj : Function.Injective f) (k : Nat) :
    Function.Injective (fun x => iterateFrom f x k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => inj (ih h)

private theorem orbitPrefix_mem_cycle (w : List (Fin n)) (k x : Nat) (valid : x < n+1)
    {y : Nat} (member : y ∈ orbitPrefix (follow w) x k) :
    y < n+1 ∧ SameCycle w x y := by
  induction k generalizing x with
  | zero => simp [orbitPrefix] at member
  | succ k ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨valid, .refl _⟩
    · obtain ⟨small,connected⟩ := ih (follow w x) (follow_valid w x valid) rest
      exact ⟨small, (SameCycle.follow_step w valid).trans connected⟩

/-- Check for a single cycle by following only column zero and looking
for an early return. The test works at any strand count. -/
def orbitCycleTest (w : List (Fin n)) : Bool :=
  (orbitPrefix (follow w) (follow w 0) n).all (· != 0)

private theorem orbitCycleTest_no_return (w : List (Fin n)) (passed : orbitCycleTest w = true)
    {k : Nat} (positive : 0 < k) (within : k ≤ n) : iterateFrom (follow w) 0 k ≠ 0 := by
  cases k with
  | zero => omega
  | succ k =>
    let tail := orbitPrefix (follow w) (follow w 0) n
    have inside : k < tail.length := by simpa only [tail,orbitPrefix_length] using
      (show k < n by omega)
    have member : iterateFrom (follow w) 0 (k+1) ∈ tail := by
      rw [iterateFrom, ← orbitPrefix_getElem _ _ _ _ (by omega : k < n)]
      exact List.getElem_mem inside
    exact bne_iff_ne.mp (List.all_eq_true.mp passed _ member)

theorem orbitCycleTest_eq (w : List (Fin n)) :
    orbitCycleTest w = decide (cycleCount w = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro test
    let f := follow w
    let orbit := orbitPrefix f 0 (n+1)
    have valid : ∀ x ∈ orbit, x < n+1 := fun x member =>
      (orbitPrefix_mem_cycle w _ 0 (by omega) member).1
    have inj : Function.Injective f := by
      intro x y same
      simpa only [f,follow_reverse] using congrArg (follow w.reverse) same
    have distinguish (i j : Nat) (lt : i < j) (within : j < n+1) :
        iterateFrom f 0 i ≠ iterateFrom f 0 j := by
      intro equal
      have later : iterateFrom f 0 j = iterateFrom f (iterateFrom f 0 (j-i)) i := by
        rw [← iterateFrom_add, Nat.sub_add_cancel (by omega : i ≤ j)]
      have returned := iterateFrom_injective inj i (later.symm.trans equal.symm)
      exact orbitCycleTest_no_return w test (by omega : 0 < j-i) (by omega : j-i ≤ n) returned
    have distinct : orbit.Nodup := by
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro i j hi hj equal
      rw [orbitPrefix_length] at hi hj
      change (orbitPrefix f 0 (n+1))[i]'(by rwa [orbitPrefix_length]) =
        (orbitPrefix f 0 (n+1))[j]'(by rwa [orbitPrefix_length]) at equal
      rw [orbitPrefix_getElem f 0 (n+1) i hi, orbitPrefix_getElem f 0 (n+1) j hj] at equal
      rcases Nat.lt_trichotomy i j with forward | rfl | backward
      · exact (distinguish i j forward hj equal).elim
      · rfl
      · exact (distinguish j i backward hi equal.symm).elim
    have complete (x : Fin (n+1)) : x.val ∈ orbit := by
      by_cases found : x.val ∈ orbit
      · exact found
      · exfalso
        let allColumns := List.range (n+1)
        have sub : orbit ⊆ allColumns.filter (· != x.val) := by
          intro y member
          refine List.mem_filter.mpr ⟨List.mem_range.mpr (valid y member), bne_iff_ne.mpr ?_⟩
          rintro rfl
          exact found member
        have short : (allColumns.filter (· != x.val)).length < allColumns.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨x.val,List.mem_range.mpr x.isLt,by simp⟩
        have bound := distinct.length_le_of_subset sub
        simp only [allColumns,List.length_range] at short
        simp only [allColumns,orbit,orbitPrefix_length] at bound
        omega
    apply (cycleCount_one_iff w).mpr
    intro x y
    exact ((orbitPrefix_mem_cycle w _ 0 (by omega) (complete x)).2).symm.trans
      (orbitPrefix_mem_cycle w _ 0 (by omega) (complete y)).2
  · intro one
    apply List.all_eq_true.mpr
    intro y member
    obtain ⟨k,inside,rfl⟩ := List.mem_iff_getElem.mp member
    have small : k < n := by simpa only [orbitPrefix_length] using inside
    rw [orbitPrefix_getElem _ _ _ _ small]
    exact bne_iff_ne.mpr (fun returned => by have limit := fullOrbit_period w one k returned; omega)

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
