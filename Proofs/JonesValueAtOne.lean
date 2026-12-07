import Proofs.BracketStateSum
import Proofs.ExactJonesEvaluator
import Proofs.ResolutionThreeRoutings

/-!
# The Jones value at one

At one the two bracket weights of a crossing are both one, while
the loop factor is minus two. Replacing the sum of the two smoothings
by the negative of the crossed routing reduces the state sum to
the component count of the actual closure.
-/

namespace Jones

open BracketStateSum ClosureRowEdges ExactEvaluator Khovanov ResolutionThreeRoutings SparseLaurent

private def weight (rs : Rows n) : Int := (-2 : Int) ^ (componentCount rs - 1)

def crossedRows (w : BraidWord n) : Rows n := w.map fun c => (c.index,.crossed)

private theorem paritySign_succ (n : Int) : paritySign (n+1) = -paritySign n := by
  unfold paritySign
  split <;> split <;> first | rfl | omega

private theorem stateSum_at_one (u : Rows n) (w : BraidWord n) :
    stateSum w (fun v _ => weight (u ++ v)) = paritySign w.length * weight (u ++ crossedRows w) := by
  induction w generalizing u with
  | nil => simp [stateSum, bracketStates, crossedRows, paritySign]
  | cons c w ih =>
    rw [stateSum_cons]
    have advance (r : Routing) :
        stateSum w (fun v _ => weight (u ++ (c.index,r) :: v)) =
          paritySign w.length * weight (u ++ (c.index,r) :: crossedRows w) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (u ++ [(c.index,r)])
    rw [advance .vertical, advance .capCup, ← Int.mul_add]
    have triple : weight (u ++ (c.index,.vertical) :: crossedRows w) +
        weight (u ++ (c.index,.capCup) :: crossedRows w) =
        -weight (u ++ (c.index,.crossed) :: crossedRows w) :=
      smoothing_weights_at_one u (crossedRows w) c.index
    rw [triple]
    simp only [crossedRows, List.map_cons, List.length_cons, Int.natCast_succ,
      paritySign_succ, Int.mul_neg, Int.neg_mul]

/-- The normalized Jones value at one is `(-2)^(components-1)`. -/
theorem jones_value_at_one (b : Braid) :
    valueAtOne (referencePolynomial b) =
      (-2 : Int) ^ (componentCount (b.word.map fun c => (c.index,.crossed)) - 1) := by
  have sumEq : ((bracketStates b.word).map fun (rows, _) => (-2 : Int) ^ (componentCount rows - 1)).sum =
      stateSum b.word (fun v _ => weight ([] ++ v)) := by
    unfold stateSum
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨rs,a⟩ _
    rfl
  rw [referencePolynomial_valueAtOne, sumEq, stateSum_at_one ([] : Rows b.gaps) b.word, ← Int.mul_assoc]
  have same : writhe b.word % 2 = (b.word.length : Int) % 2 := by rw [length_eq_writhe_add]; omega
  have sq : paritySign (writhe b.word) * paritySign b.word.length = 1 := by
    unfold paritySign
    rw [same]
    split <;> decide
  rw [sq, Int.one_mul]
  rfl

theorem jones_value_at_one_of_knot (b : Braid) (knot : IsKnot b) :
    valueAtOne (referencePolynomial b) = 1 := by
  have single : componentCount (b.word.map fun c => (c.index,.crossed)) = 1 := knot
  rw [jones_value_at_one, single]
  rfl

end Jones
