import Proofs.JonesCyclicInvariance
import Proofs.StabilizationSmoothing

/-!
# Jones coefficients under the defining stabilization

The new vertical smoothing adds a circle and the cap-and-cup
smoothing leaves the count alone. The extra loop factor cancels one
monomial against the cap-and-cup term. The remaining monomial
cancels the change in writhe normalization.
-/

namespace Jones

open StabilizationSmoothing

private theorem bracketStates_widen (word : BraidWord n) :
    bracketStates (word.map Crossing.widen) =
      (bracketStates word).map fun (rows, s) => (rows.map widenRow, s) := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    simp only [List.map_cons, bracketStates, ih, List.flatMap_map, List.map_flatMap,
      List.map_nil, Crossing.widen, widenRow]

private theorem componentCount_positive (rows : Rows n) : 0 < componentCount rows := by
  obtain ⟨block, member, _, _⟩ := ResolutionComponents.marked_vertex_unique_block rows
  rw [← ResolutionComponents.closedComponents_length]
  exact List.length_pos_of_mem member

private theorem stabilized_pair (rows : Rows n) (s : Sign) (e a : Int) :
    loopPowerCoefficient
        (componentCount (rows.map widenRow ++ [(Fin.last n, .vertical)]) - 1) (e - (a + s.exponent)) +
      loopPowerCoefficient
        (componentCount (rows.map widenRow ++ [(Fin.last n, .capCup)]) - 1) (e - (a - s.exponent)) =
      -loopPowerCoefficient (componentCount rows - 1) (e - 3 * s.exponent - a) := by
  rw [componentCount_stabilize_vertical, componentCount_stabilize_capCup]
  have pos := componentCount_positive rows
  have count : componentCount rows + 1 - 1 = (componentCount rows - 1) + 1 := by omega
  rw [count, loopPowerCoefficient]
  cases s <;> simp only [Sign.exponent]
  · rw [show e - (a + 1) - 2 = e - 3 * 1 - a by omega,
      show e - (a + 1) + 2 = e - (a - 1) by omega]
    omega
  · rw [show e - (a + -1) + 2 = e - 3 * (-1) - a by omega,
      show e - (a + -1) - 2 = e - (a - (-1)) by omega]
    omega

private theorem bracketCoefficient_stabilize (word : BraidWord n) (s : Sign) (e : Int) :
    bracketCoefficient (word.map Crossing.widen ++ [⟨Fin.last n, s⟩]) e =
      -bracketCoefficient word (e - 3 * s.exponent) := by
  rw [← bracketCoefficient_cycle_single]
  simp only [bracketCoefficient, bracketStates, bracketStates_widen, List.flatMap_map]
  induction bracketStates word with
  | nil => rfl
  | cons state states ih =>
    obtain ⟨rows, a⟩ := state
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
      List.sum_cons, CircularSmoothingGraph.componentCount_cons_append]
    rw [ih]
    have pair := stabilized_pair rows s e a
    omega

/-- Both signs of the defining right Markov stabilization preserve every
normalized Jones coefficient. -/
theorem jonesCoefficient_stabilize (word : BraidWord n) (s : Sign) :
    jonesCoefficient ⟨n+1, word.map Crossing.widen ++ [⟨Fin.last n, s⟩]⟩ =
      jonesCoefficient ⟨n, word⟩ := by
  let d := (word.map fun x => x.sign.exponent).sum
  let larger := word.map Crossing.widen ++ [⟨Fin.last n, s⟩]
  have writhe : (larger.map fun x => x.sign.exponent).sum = d + s.exponent := by
    simp [larger, d, List.map_append, List.sum_append, List.map_map, Function.comp_def, Crossing.widen]
  funext e
  change ((if (larger.map fun x => x.sign.exponent).sum % 2 = 0 then 1 else -1) *
      bracketCoefficient larger (e + 3 * (larger.map fun x => x.sign.exponent).sum)) =
    ((if d % 2 = 0 then 1 else -1) * bracketCoefficient word (e + 3 * d))
  rw [writhe, bracketCoefficient_stabilize word s,
    show e + 3 * (d + s.exponent) - 3 * s.exponent = e + 3 * d by omega]
  by_cases even : d % 2 = 0
  · have odd : (d + s.exponent) % 2 ≠ 0 := by cases s <;> simp only [Sign.exponent] <;> omega
    simp [even, odd]
  · have even' : (d + s.exponent) % 2 = 0 := by cases s <;> simp only [Sign.exponent] <;> omega
    simp [even, even']

end Jones
