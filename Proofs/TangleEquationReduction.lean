import Proofs.TwoStrandBracket

/-!
# The two probes in the rational-tangle reduction

Write the Sikora bracket vector in the order (horizontal strands, side
cap-cup), using horizontal stacking. The two probes are numerator closure
and numerator closure after adding the integral tangle `⟨1⟩`.
-/

namespace Jones.TangleEquation

open TL₂

/-- Rotation interchanges the two noncrossing matchings. -/
def rotate (x : Vector R) : Vector R := ⟨x.capCup, x.through⟩

/-- In Sikora's convention, `⟨1⟩` has horizontal smoothing weight `A⁻¹`. -/
def addOne (x : Vector (Int → Int)) : Vector (Int → Int) :=
  prependCrossing (-1) x

/-- A scalar multiple of the horizontal basis matching. -/
def throughWeighted (p : Int → Int) : Vector (Int → Int) := ⟨p, fun _ => 0⟩

/-- Rotate a tangle with bracket vector `(p, 0)`. Its two numerator
brackets are `p` and `-A³ p`. -/
theorem rotated_probes (p : Int → Int) :
    throughClosure (rotate (throughWeighted p)) = p ∧
      throughClosure (addOne (rotate (throughWeighted p))) = (fun e => -p (e - 3)) := by
  constructor
  · funext e
    simp [throughClosure, rotate, throughWeighted, mulDelta]
  · funext e
    rw [addOne, throughClosure_prependCrossing]
    simp [throughClosure, capCupClosure, rotate, throughWeighted, mulDelta]
    rw [show e + -1 - 2 = e - 3 by omega, show e + -1 + 2 = e + 1 by omega]
    omega

/-- The expected framing corrections recover the same normalized
coefficients from both probes. -/
theorem normalized_rotated_probes (p : Int → Int) :
    normalize 0 (throughClosure (rotate (throughWeighted p))) = p ∧
      normalize 1 (throughClosure (addOne (rotate (throughWeighted p)))) = p := by
  obtain ⟨h₀, h₁⟩ := rotated_probes p
  constructor
  · rw [h₀]
    funext e
    simp [normalize]
  · rw [h₁]
    funext e
    simp [normalize]

/-- Coefficients of the bracket of a framed unknot. -/
def frameMonomial (f : Int) : Int → Int := normalize (-f) oneCoefficient

private theorem frameMonomial_nonzero (f : Int) : frameMonomial f (3 * f) ≠ 0 := by
  simp [frameMonomial, normalize, oneCoefficient,
    show 3 * f + 3 * -f = 0 by omega]
  split <;> decide

theorem frameMonomial_injective : Function.Injective frameMonomial := by
  intro f g h
  have hn := frameMonomial_nonzero f
  rw [h] at hn
  by_cases he : f = g
  · exact he
  · exfalso
    have ne : 3 * f + 3 * -g ≠ 0 := by omega
    exact hn (by simp [frameMonomial, normalize, oneCoefficient, ne])

/-- The two unframed unknot solutions `∞` and `-1/2` in Sikora's
example have framing gaps `1` and `-3`. No choices of their initial
framing twists make both framed probes agree. -/
theorem framing_separates_unframed_solutions (f g : Int) :
    ¬ (frameMonomial f = frameMonomial (g + 2) ∧
       frameMonomial (f + 1) = frameMonomial (g - 1)) := by
  rintro ⟨h₀, h₁⟩
  have e₀ := frameMonomial_injective h₀
  have e₁ := frameMonomial_injective h₁
  omega

/-- The connectivity of the two proper arcs of a two-tangle. -/
inductive EndMatching where
  | horizontal
  | vertical
  | diagonal
  deriving DecidableEq

private abbrev nw : Vertex := (0, 0)
private abbrev ne : Vertex := (0, 1)
private abbrev sw : Vertex := (1, 0)
private abbrev se : Vertex := (1, 1)

private def matchingEdges : EndMatching → List Edge
  | .horizontal => [(nw, ne), (sw, se)]
  | .vertical => [(nw, sw), (ne, se)]
  | .diagonal => [(nw, se), (ne, sw)]

private def rightSwap (v : Vertex) : Vertex :=
  if v = ne then se else if v = se then ne else v

/-- Take the numerator closure, optionally after a half-twist on the right.
The closed components in the input tangle contribute separately. -/
def numeratorComponents (matching : EndMatching) (closed : Nat) (addTwist : Bool) : Nat :=
  let arcs := matchingEdges matching
  let arcs := if addTwist then arcs.map (fun (u, v) => (rightSwap u, rightSwap v)) else arcs
  let closure : List Edge := [(nw, ne), (sw, se)]
  closed + (((arcs ++ closure).foldl joinComponents [[nw], [ne], [sw], [se]]).length)

/-- Both probes are knots exactly for the vertical matching with no
closed components. This test uses connectivity independently of brackets. -/
theorem both_numerator_components_one (matching : EndMatching) (closed : Nat) :
    numeratorComponents matching closed false = 1 ∧ numeratorComponents matching closed true = 1 ↔
      closed = 0 ∧ matching = .vertical := by
  cases matching <;> simp [numeratorComponents, matchingEdges, rightSwap, joinComponents] <;> omega

/-- The two probes of a through tangle with a two-component unlink
polynomial tied into one arc retain the factor `δ` after normalization. -/
theorem two_component_factor_survives :
    let p := mulDelta oneCoefficient
    normalize 0 (throughClosure (rotate (throughWeighted p))) = p ∧
    normalize 1 (throughClosure (addOne (rotate (throughWeighted p)))) = p ∧
    p ≠ oneCoefficient ∧
    numeratorComponents .vertical 1 false = 2 ∧ numeratorComponents .vertical 1 true = 2 := by
  dsimp only
  obtain ⟨h₀, h₁⟩ := normalized_rotated_probes (mulDelta oneCoefficient)
  refine ⟨h₀, h₁, ?_, by decide, by decide⟩
  intro h
  have he := congrFun h 2
  exact (by decide : (-1 : Int) ≠ 0) he

/-- Consequence of the reduced bracket vector and the two independent
tests. The braid realizations must verify the constituent counts and the
normalized closure coefficients. It suffices to rule out both closures
being unknots. -/
theorem counterexample_of_two_probe_realizations (b₀ b₁ : Braid) (x : Vector (Int → Int))
    (reducedBracket : x = throughWeighted oneCoefficient)
    (knot₀ : IsKnot b₀) (knot₁ : IsKnot b₁)
    (realize₀ : jonesCoefficient b₀ =
      normalize 0 (throughClosure (rotate x)))
    (realize₁ : jonesCoefficient b₁ =
      normalize 1 (throughClosure (addOne (rotate x))))
    (separate : ¬ (IsUnknot b₀ ∧ IsUnknot b₁)) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b := by
  subst x
  obtain ⟨h₀, h₁⟩ := normalized_rotated_probes oneCoefficient
  by_cases trivial : IsUnknot b₀
  · exact ⟨b₁, knot₁, realize₁.trans h₁, fun h => separate ⟨trivial, h⟩⟩
  · exact ⟨b₀, knot₀, realize₀.trans h₀, trivial⟩

end Jones.TangleEquation
