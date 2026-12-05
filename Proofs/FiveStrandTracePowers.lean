import Proofs.FiveStrandLaurentIdentity
import Proofs.MatrixTraceDerivatives

/-! Concatenation gives matrix multiplication for the two five-strand blocks. -/

namespace Jones.TL₅

open Lean.Grind FiniteRingSum MatrixTraceDerivatives

variable {K : Type} [CommRing K]

private def LinearAction {n : Nat} (act : (Fin n → K) → Fin n → K) : Prop :=
  ∀ (s : K) (u v : Fin n → K) (j : Fin n),
    act (fun i => s*u i + v i) j = s*act u j + act v j

private theorem linearAction_zero {n : Nat} (act : (Fin n → K) → Fin n → K)
    (linear : LinearAction act) (j : Fin n) : act (fun _ => 0) j = 0 := by
  have zero := linear 1 (fun _ => 0) (fun _ => 0) j
  simp only [Semiring.one_mul, Semiring.add_zero] at zero
  grind

private def standardBasis {n : Nat} (i j : Fin n) : K := if j = i then 1 else 0

private def actionMatrix {n : Nat} (act : (Fin n → K) → Fin n → K) : SqMatrix (Fin n) K :=
  fun i j => act (standardBasis j) i

private theorem linearAction_sum {n : Nat} (act : (Fin n → K) → Fin n → K)
    (linear : LinearAction act) (u : Fin n → K) (indices : List (Fin n)) (j : Fin n) :
    act (fun i => sumOver indices (fun k => standardBasis k i * u k)) j =
      sumOver indices (fun k => act (standardBasis k) j * u k) := by
  induction indices with
  | nil => exact linearAction_zero act linear j
  | cons k ks ih =>
    change act (fun i => standardBasis k i*u k + sumOver ks (fun r => standardBasis r i*u r)) j =
      act (standardBasis k) j*u k + _
    rw [show (fun i => standardBasis k i*u k + sumOver ks (fun r => standardBasis r i*u r)) =
      (fun i => u k*standardBasis k i + sumOver ks (fun r => standardBasis r i*u r)) from
      funext fun i => congrArg (· + sumOver ks (fun r => standardBasis r i*u r)) (CommSemiring.mul_comm ..),
      linear, ih, CommSemiring.mul_comm (u k)]
    rfl

private theorem standardBasis_expand {n : Nat} (u : Fin n → K) (i : Fin n) :
    sumOver (List.finRange n) (fun k => standardBasis k i*u k) = u i := by
  change sumOver (List.finRange n) (fun k => (if i = k then 1 else 0)*u k) = u i
  have term (k : Fin n) : (if i = k then 1 else 0)*u k = if k = i then u k else 0 := by
    by_cases h : k = i <;> simp [h, Ne.symm, Semiring.one_mul, Semiring.zero_mul]
  simp only [term, sumOver_single u i _ (List.nodup_finRange _), List.mem_finRange, ite_true]

private theorem actionMatrix_comp {n : Nat} (f g : (Fin n → K) → Fin n → K) (linear : LinearAction f) :
    actionMatrix (fun u => f (g u)) = matrixMul (List.finRange n) (actionMatrix f) (actionMatrix g) := by
  funext i j
  let u := g (standardBasis j)
  change f u i = sumOver (List.finRange n) (fun k => f (standardBasis k) i*u k)
  have matrix := linearAction_sum f linear u (List.finRange n) i
  simp only [standardBasis_expand] at matrix
  exact matrix

private theorem burauWord4_linear (t ti : K) (w : BraidWord 4) : LinearAction (burauWord4 t ti w) := by
  intro s u v j
  induction w generalizing j with
  | nil => rfl
  | cons c w ih =>
    have h : ∀ i, burauWord4 t ti w (fun k => s*u k+v k) i =
        s*burauWord4 t ti w u i+burauWord4 t ti w v i := by
      exact ih
    simp only [burauWord4, funext h, burauGenerator4]
    split
    · split <;> split <;> cases c.sign <;> grind
    · rfl

private theorem burauWord4_append (t ti : K) (w z : BraidWord 4) (u : Column4 K) :
    burauWord4 t ti (w++z) u = burauWord4 t ti w (burauWord4 t ti z u) := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [List.cons_append, burauWord4, ih]

/-- The four-dimensional word action with its column convention. -/
def burauWordMatrix (t ti : K) (w : BraidWord 4) : SqMatrix (Fin 4) K :=
  actionMatrix (burauWord4 t ti w)

theorem burauWordMatrix_append (t ti : K) (w z : BraidWord 4) :
    burauWordMatrix t ti (w++z) =
      matrixMul (List.finRange 4) (burauWordMatrix t ti w) (burauWordMatrix t ti z) := by
  have h := funext (burauWord4_append t ti w z)
  simp only [burauWordMatrix, h]
  exact actionMatrix_comp _ _ (burauWord4_linear t ti w)

theorem burauWordMatrix_trace (t ti : K) (w : BraidWord 4) :
    matrixTrace (List.finRange 4) (burauWordMatrix t ti w) = standardBurauTrace4 t ti w := by
  have indices : List.finRange 4 = [0,1,2,3] := by decide +kernel
  rw [indices]
  have basis (i : Fin 4) : standardBasis (K := K) i = supported i 1 := rfl
  simp [matrixTrace, sumOver, burauWordMatrix, actionMatrix, standardBurauTrace4, sum4,
    basis, Semiring.add_zero, Semiring.add_assoc]

section

variable [Inhabited K]

omit [CommRing K] in
private theorem rowLookup (u : Fin 5 → K) (j : Fin 5) : (Array.ofFn u)[j.val]! = u j := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem throughWord_linear (t ti : K) (w : BraidWord 4) (s : K) (u v z : Array K)
    (relation : ∀ j : Fin 5, z[j.val]! = s*u[j.val]!+v[j.val]!) (j : Fin 5) :
    (oneThroughLaurentApplyRow t ti z w)[j.val]! =
      s*(oneThroughLaurentApplyRow t ti u w)[j.val]!+(oneThroughLaurentApplyRow t ti v w)[j.val]! := by
  induction w generalizing u v z with
  | nil => exact relation j
  | cons c w ih =>
    apply ih
    intro i
    simp only [oneThroughLaurentRowAdvance, rowLookup, relation]
    split <;> grind

private theorem throughWord_congr (t ti : K) (w : BraidWord 4) (u v : Array K)
    (relation : ∀ j : Fin 5, u[j.val]! = v[j.val]!) (j : Fin 5) :
    (oneThroughLaurentApplyRow t ti u w)[j.val]! = (oneThroughLaurentApplyRow t ti v w)[j.val]! := by
  have h (i : Fin 5) : u[i.val]! = 0*v[i.val]!+v[i.val]! := by
    simpa only [Semiring.zero_mul, Semiring.add_comm (0 : K), Semiring.add_zero] using relation i
  simpa only [Semiring.zero_mul, Semiring.add_comm (0 : K), Semiring.add_zero] using throughWord_linear t ti w 0 v v u h j

private def throughAction (t ti : K) (w : BraidWord 4) (u : Fin 5 → K) (j : Fin 5) : K :=
  (oneThroughLaurentApplyRow t ti (Array.ofFn u) w)[j.val]!

private theorem throughAction_linear (t ti : K) (w : BraidWord 4) : LinearAction (throughAction t ti w) := by
  intro s u v j
  apply throughWord_linear t ti w s
  intro i
  simp only [rowLookup]

private theorem throughAction_append (t ti : K) (w z : BraidWord 4) (u : Fin 5 → K) :
    throughAction t ti (w++z) u = throughAction t ti z (throughAction t ti w u) := by
  funext j
  have combine : oneThroughLaurentApplyRow t ti (Array.ofFn u) (w++z) =
      oneThroughLaurentApplyRow t ti (oneThroughLaurentApplyRow t ti (Array.ofFn u) w) z :=
    List.foldl_append ..
  unfold throughAction
  rw [combine]
  exact throughWord_congr t ti z _ _ (fun i =>
    (rowLookup (fun k => (oneThroughLaurentApplyRow t ti (Array.ofFn u) w)[k.val]!) i).symm) j

/-- The one-through-strand row action written as a matrix on columns. -/
def throughWordMatrix (t ti : K) (w : BraidWord 4) : SqMatrix (Fin 5) K :=
  actionMatrix (throughAction t ti w)

theorem throughWordMatrix_append (t ti : K) (w z : BraidWord 4) :
    throughWordMatrix t ti (w++z) =
      matrixMul (List.finRange 5) (throughWordMatrix t ti z) (throughWordMatrix t ti w) := by
  have h := funext (throughAction_append t ti w z)
  simp only [throughWordMatrix, h]
  exact actionMatrix_comp _ _ (throughAction_linear t ti z)

theorem throughWordMatrix_trace (t ti : K) (w : BraidWord 4) :
    matrixTrace (List.finRange 5) (throughWordMatrix t ti w) = oneThroughLaurentTrace t ti w := by
  have sum (xs : List (Fin 5)) (f : Fin 5 → K) : sumOver xs f = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [sumOver] at ih ⊢; exact congrArg (f x + ·) ih
  rw [matrixTrace, sum, oneThroughLaurentTrace]
  congr 1

end

/-- The two specialized traces of a positive braid power are traces of matrix powers. -/
theorem wordPower_traces [Inhabited K] (t ti : K) (w : BraidWord 4) (n : Nat) :
    let power := (List.replicate (n+1) w).flatten
    standardBurauTrace4 t ti power =
        matrixTrace (List.finRange 4) (matrixPositivePower (List.finRange 4) (burauWordMatrix t ti w) n) ∧
      oneThroughLaurentTrace t ti power =
        matrixTrace (List.finRange 5) (matrixPositivePower (List.finRange 5) (throughWordMatrix t ti w) n) := by
  have burau (m : Nat) : burauWordMatrix t ti ((List.replicate (m+1) w).flatten) =
      matrixPositivePower (List.finRange 4) (burauWordMatrix t ti w) m := by
    induction m with
    | zero => simp [matrixPositivePower]
    | succ m ih => rw [List.replicate_succ, List.flatten_cons, burauWordMatrix_append, ih, matrixPositivePower]
  have through (m : Nat) : throughWordMatrix t ti ((List.replicate (m+1) w).flatten) =
      matrixPositivePower (List.finRange 5) (throughWordMatrix t ti w) m := by
    induction m with
    | zero => simp [matrixPositivePower]
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, throughWordMatrix_append, ih]
      exact matrixPositivePower_mul (List.finRange 5) (throughWordMatrix t ti w) m 0
  simp only [← burauWordMatrix_trace, ← throughWordMatrix_trace, burau, through, and_self]

end Jones.TL₅
