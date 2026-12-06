import Proofs.ClosurePermutation

/-! A one-component closure forces the orbit of column zero to have full size. -/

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
