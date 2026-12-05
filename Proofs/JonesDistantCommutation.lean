import Proofs.BracketStateSum
import Proofs.DistantResolution
import Proofs.KhovanovEuler

/-!
# Jones coefficients under distant commutation

Swapping crossings on disjoint strand pairs preserves the weight of each
corresponding smoothing and the total writhe.
-/

namespace Jones

open BracketStateSum Khovanov

private theorem stateSum_two (c d : Crossing n) (v : BraidWord n)
    (f : List (Fin n × Routing) → Int → Int) :
    stateSum (c :: d :: v) f = stateSum v (fun rs a =>
      (f ((c.index, .vertical) :: (d.index, .vertical) :: rs) (a + d.sign.exponent + c.sign.exponent) +
        f ((c.index, .vertical) :: (d.index, .capCup) :: rs) (a - d.sign.exponent + c.sign.exponent)) +
      (f ((c.index, .capCup) :: (d.index, .vertical) :: rs) (a + d.sign.exponent - c.sign.exponent) +
        f ((c.index, .capCup) :: (d.index, .capCup) :: rs) (a - d.sign.exponent - c.sign.exponent))) := by
  simp only [stateSum_add, stateSum_cons]

/-- All Jones coefficients are unchanged when crossings on distant generators
are swapped in a braid word. -/
theorem jonesCoefficient_commute_in_context (u v : BraidWord n) (c d : Crossing n)
    (apart : c.index.val + 1 < d.index.val ∨ d.index.val + 1 < c.index.val) :
    jonesCoefficient ⟨n, u ++ c :: d :: v⟩ = jonesCoefficient ⟨n, u ++ d :: c :: v⟩ := by
  have sameWrithe : writhe (u ++ c :: d :: v) = writhe (u ++ d :: c :: v) := by
    simp only [writhe, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  funext e
  change paritySign (writhe (u ++ c :: d :: v)) *
      stateSum (u ++ c :: d :: v) (fun rs a =>
        loopPowerCoefficient (componentCount rs - 1) (e + 3 * writhe (u ++ c :: d :: v) - a)) =
    paritySign (writhe (u ++ d :: c :: v)) *
      stateSum (u ++ d :: c :: v) (fun rs a =>
        loopPowerCoefficient (componentCount rs - 1) (e + 3 * writhe (u ++ d :: c :: v) - a))
  rw [sameWrithe]
  let degree := e + 3 * writhe (u ++ d :: c :: v)
  apply congrArg (paritySign (writhe (u ++ d :: c :: v)) * ·)
  rw [stateSum_append, stateSum_append]
  apply congrArg (stateSum u)
  funext before a
  rw [stateSum_two, stateSum_two]
  apply congrArg (stateSum v)
  funext after b
  let weight (rs : List (Fin n × Routing)) (exp : Int) :=
    loopPowerCoefficient (componentCount (before ++ rs) - 1) (degree - (a + exp))
  change
    (weight ((c.index, .vertical) :: (d.index, .vertical) :: after) (b + d.sign.exponent + c.sign.exponent) +
      weight ((c.index, .vertical) :: (d.index, .capCup) :: after) (b - d.sign.exponent + c.sign.exponent)) +
    (weight ((c.index, .capCup) :: (d.index, .vertical) :: after) (b + d.sign.exponent - c.sign.exponent) +
      weight ((c.index, .capCup) :: (d.index, .capCup) :: after) (b - d.sign.exponent - c.sign.exponent)) =
    (weight ((d.index, .vertical) :: (c.index, .vertical) :: after) (b + c.sign.exponent + d.sign.exponent) +
      weight ((d.index, .vertical) :: (c.index, .capCup) :: after) (b - c.sign.exponent + d.sign.exponent)) +
    (weight ((d.index, .capCup) :: (c.index, .vertical) :: after) (b + c.sign.exponent - d.sign.exponent) +
      weight ((d.index, .capCup) :: (c.index, .capCup) :: after) (b - c.sign.exponent - d.sign.exponent))
  have swap (rc rd : Routing) (x y : Int) (sameDegree : x = y) :
      weight ((c.index, rc) :: (d.index, rd) :: after) x =
        weight ((d.index, rd) :: (c.index, rc) :: after) y := by
    dsimp [weight]
    rw [DistantResolution.componentCount_commute before after (c.index, rc) (d.index, rd) apart, sameDegree]
  rw [swap .vertical .vertical _ (b + c.sign.exponent + d.sign.exponent) (by omega),
    swap .vertical .capCup _ (b + c.sign.exponent - d.sign.exponent) (by omega),
    swap .capCup .vertical _ (b - c.sign.exponent + d.sign.exponent) (by omega),
    swap .capCup .capCup _ (b - c.sign.exponent - d.sign.exponent) (by omega)]
  omega

end Jones
