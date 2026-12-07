import Proofs.FoxColoringObstruction
import Proofs.ClosurePermutation

/-!
# Permutation colors on four symbols

The six transpositions project to three complementary pairs, and the
six four-cycles project to three pairs of inverses. Each quotient has
the three-color Fox rule. Within a fiber the permutations commute.
-/

namespace Jones.TemperleyLiebZero.Tensor

open Lean.Grind
open ClosurePermutation (follow)

/-- Local color propagation with a right action and its inverse. -/
def paletteCrossing {α : Type} (over undo : α → α → α) (sign : Sign) (i : Nat)
    (colors : Nat → α) (j : Nat) : α :=
  if j = i then
    if sign = .positive then colors (i+1) else undo (colors (i+1)) (colors i)
  else if j = i+1 then
    if sign = .positive then over (colors i) (colors (i+1)) else colors i
  else colors j

/-- Read the local color rule from the top to the bottom of a braid. -/
def paletteWord {α : Type} (over undo : α → α → α) (w : BraidWord n)
    (colors : Nat → α) : Nat → α :=
  w.foldl (fun v c => paletteCrossing over undo c.sign c.index.val v) colors

private theorem paletteCrossing_fox {α K : Type} [CommRing K] (over undo : α → α → α)
    (quotient : α → K) (affine : ∀ x y, quotient (over x y) = 2*quotient y-quotient x)
    (inverseAffine : ∀ x y, quotient (undo x y) = 2*quotient y-quotient x)
    (sign : Sign) (i : Nat) (v : Nat → α) :
    quotient ∘ paletteCrossing over undo sign i v =
      foxCrossing sign.flip i (quotient ∘ v) := by
  funext j
  have different : i ≠ i+1 := by omega
  by_cases left : j = i
  · subst j
    cases sign <;> simp only [Function.comp_apply, paletteCrossing, foxCrossing,
      Sign.flip, inverseAffine, true_or, ite_true, ite_false, reduceCtorEq] <;> grind only
  by_cases right : j = i+1
  · subst j
    cases sign <;> simp only [Function.comp_apply, paletteCrossing, foxCrossing,
      Sign.flip, affine, Ne.symm different, or_true, ite_true, ite_false, reduceCtorEq] <;> grind only
  simp only [Function.comp_apply, paletteCrossing, foxCrossing, left, right, or_false, ite_false]

private theorem paletteWord_fox {α K : Type} [CommRing K] (over undo : α → α → α)
    (quotient : α → K) (affine : ∀ x y, quotient (over x y) = 2*quotient y-quotient x)
    (inverseAffine : ∀ x y, quotient (undo x y) = 2*quotient y-quotient x)
    (w : BraidWord n) (v : Nat → α) :
    quotient ∘ paletteWord over undo w v = foxColorWord w (quotient ∘ v) := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    change quotient ∘ paletteWord over undo w (paletteCrossing over undo c.sign c.index.val v) =
      foxColorWord w (foxCrossing c.sign.flip c.index.val (quotient ∘ v))
    rw [ih, paletteCrossing_fox over undo quotient affine inverseAffine]

private theorem paletteWord_off {α : Type} (over undo : α → α → α)
    (w : BraidWord n) (v : Nat → α) (j : Nat) (outside : n < j) :
    paletteWord over undo w v j = v j := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    change paletteWord over undo w (paletteCrossing over undo c.sign c.index.val v) j = _
    have bound := c.index.isLt
    rw [ih]
    simp only [paletteCrossing, show j ≠ c.index.val by omega,
      show j ≠ c.index.val+1 by omega, ite_false]

private theorem paletteCrossing_swaps {α : Type} (over undo : α → α → α)
    (sign : Sign) (i : Nat) (v : Nat → α)
    (leftColor : over (v i) (v (i+1)) = v i) (rightColor : undo (v (i+1)) (v i) = v (i+1)) :
    paletteCrossing over undo sign i v = v ∘ ClosurePermutation.swap i := by
  funext j
  by_cases left : j = i
  · simp [paletteCrossing, ClosurePermutation.swap, left, rightColor, ite_self]
  by_cases right : j = i+1
  · simp [paletteCrossing, ClosurePermutation.swap, right, leftColor, ite_self]
  simp [paletteCrossing, ClosurePermutation.swap, left, right]

private theorem paletteWord_follows {α β : Type} (over undo : α → α → α) (quotient : α → β)
    (fiber : ∀ x y, quotient x = quotient y → over x y = x)
    (inverseFiber : ∀ x y, quotient x = quotient y → undo x y = x)
    (w : BraidWord n) (v : Nat → α) (q : β) (uniform : ∀ j < n+1, quotient (v j) = q) (x : Nat) :
    paletteWord over undo w v (follow (w.map Crossing.index) x) = v x := by
  induction w generalizing v x with
  | nil => rfl
  | cons c w ih =>
    let i := c.index.val
    have left := Nat.lt_trans c.index.isLt (Nat.lt_succ_self n)
    have right := Nat.succ_lt_succ c.index.isLt
    have same := (uniform i left).trans (uniform (i+1) right).symm
    have swapColors := paletteCrossing_swaps over undo c.sign i v
      (fiber _ _ same) (inverseFiber _ _ same.symm)
    have remains (j : Nat) (inside : j < n+1) : quotient ((v ∘ ClosurePermutation.swap i) j) = q := by
      apply uniform
      exact ClosurePermutation.follow_valid ([c.index]) j inside
    change paletteWord over undo w (paletteCrossing over undo c.sign i v)
      (follow (w.map Crossing.index) (ClosurePermutation.swap i x)) = _
    rw [swapColors, ih _ remains]
    simp only [Function.comp_apply, ClosurePermutation.swap_involutive]

private theorem paletteWord_constant_of_uniform {α β : Type}
    (over undo : α → α → α) (quotient : α → β)
    (fiber : ∀ x y, quotient x = quotient y → over x y = x)
    (inverseFiber : ∀ x y, quotient x = quotient y → undo x y = x)
    {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) (v : Nat → α)
    (uniform : ∀ j < n+1, quotient (v j) = quotient (v 0))
    (fixed : ∀ j < n+1, paletteWord over undo w v j = v j)
    (j : Nat) (inside : j < n+1) : v j = v 0 := by
  have follows := paletteWord_follows over undo quotient fiber inverseFiber w v (quotient (v 0)) uniform
  have fixedWhole (k : Nat) : paletteWord over undo w v k = v k := by
    by_cases inside : k < n+1
    · exact fixed k inside
    · exact paletteWord_off over undo w v k (by omega)
  have preserved (k : Nat) : v (follow (w.map Crossing.index) k) = v k :=
    (fixedWhole _).symm.trans (follows k)
  have cycle := (ClosurePermutation.isKnot_iff_singleCycle ⟨n,w⟩).mp knot ⟨j,inside⟩ 0
  exact (cycle.invariant (p := fun k => v k = v 0) (fun k => by rw [preserved])).mpr rfl

/-- A Fox quotient with commuting fibers forces every fixed palette
coloring of a unit-Jones knot to be constant. -/
theorem paletteWord_constant_of_foxQuotient {α K : Type} [CommRing K]
    (over undo : α → α → α) (quotient : α → K)
    (affine : ∀ x y, quotient (over x y) = 2*quotient y-quotient x)
    (inverseAffine : ∀ x y, quotient (undo x y) = 2*quotient y-quotient x)
    (fiber : ∀ x y, quotient x = quotient y → over x y = x)
    (inverseFiber : ∀ x y, quotient x = quotient y → undo x y = x)
    {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (v : Nat → α) (fixed : ∀ j < n+1, paletteWord over undo w v j = v j)
    (j : Nat) (inside : j < n+1) : v j = v 0 := by
  have projected : ∀ k < n+1, foxColorWord w (quotient ∘ v) k = (quotient ∘ v) k := by
    intro k hk
    rw [← paletteWord_fox over undo quotient affine inverseAffine w v]
    exact congrArg quotient (fixed k hk)
  have uniform := foxColorWord_constant_of_unitJones knot unit (quotient ∘ v) projected
  exact paletteWord_constant_of_uniform over undo quotient fiber inverseFiber knot v uniform fixed j inside

private theorem paletteCrossing_congr {α : Type} (over undo : α → α → α)
    (sign : Sign) (i width : Nat) (room : i+1 < width) (v u : Nat → α)
    (same : ∀ j < width, v j = u j) (j : Nat) (inside : j < width) :
    paletteCrossing over undo sign i v j = paletteCrossing over undo sign i u j := by
  simp only [paletteCrossing, same i (by omega), same (i+1) room, same j inside]

/-- Color transport on a strand only uses inputs within the braid width. -/
theorem paletteWord_congr {α : Type} (over undo : α → α → α) (w : BraidWord n)
    (v u : Nat → α) (same : ∀ j < n+1, v j = u j) (j : Nat) (inside : j < n+1) :
    paletteWord over undo w v j = paletteWord over undo w u j := by
  induction w generalizing v u with
  | nil => exact same j inside
  | cons c w ih =>
    exact ih _ _
      (paletteCrossing_congr over undo c.sign c.index.val (n+1)
        (Nat.succ_lt_succ c.index.isLt) v u same)

/-- A map preserving both local palette rules preserves color transport. -/
theorem paletteWord_map {α β : Type} (over undo : α → α → α) (otherOver otherUndo : β → β → β)
    (map : α → β) (mapsOver : ∀ x y, map (over x y) = otherOver (map x) (map y))
    (mapsUndo : ∀ x y, map (undo x y) = otherUndo (map x) (map y))
    (w : BraidWord n) (v : Nat → α) :
    map ∘ paletteWord over undo w v = paletteWord otherOver otherUndo w (map ∘ v) := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    change map ∘ paletteWord over undo w (paletteCrossing over undo c.sign c.index.val v) =
      paletteWord otherOver otherUndo w (paletteCrossing otherOver otherUndo c.sign c.index.val (map ∘ v))
    rw [ih]
    congr 1
    funext j
    by_cases left : j = c.index.val <;> by_cases right : j = c.index.val+1 <;> cases c.sign <;>
      simp [paletteCrossing, left, right, mapsOver, mapsUndo]

/-- Every fixed coloring of a knot has a constant conjugation-invariant
label. -/
theorem paletteWord_label_constant_of_knot {α β : Type} (over undo : α → α → α)
    (label : α → β) (overSame : ∀ x y, label (over x y) = label x)
    (undoSame : ∀ x y, label (undo x y) = label x)
    {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) (v : Nat → α)
    (fixed : ∀ j < n+1, paletteWord over undo w v j = v j) (j : Nat) (inside : j < n+1) :
    label (v j) = label (v 0) := by
  let trivial (a _ : β) := a
  have projects := paletteWord_map over undo trivial trivial label overSame undoSame w v
  have projected : ∀ k < n+1, paletteWord trivial trivial w (label ∘ v) k = (label ∘ v) k := by
    intro k hk
    rw [← projects]
    exact congrArg label (fixed k hk)
  exact paletteWord_constant_of_uniform trivial trivial (fun _ => ()) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) knot (label ∘ v) (fun _ _ => rfl) projected j inside

/-- Lift a fixed coloring through an injective map of palettes. -/
theorem fixed_subpalette {α β : Type} (over undo : α → α → α) (otherOver otherUndo : β → β → β)
    (embed : α → β) (injective : Function.Injective embed)
    (mapsOver : ∀ x y, embed (over x y) = otherOver (embed x) (embed y))
    (mapsUndo : ∀ x y, embed (undo x y) = otherUndo (embed x) (embed y))
    (w : BraidWord n) (v : Nat → α) (u : Nat → β)
    (same : ∀ j < n+1, embed (v j) = u j) (fixed : ∀ j < n+1, paletteWord otherOver otherUndo w u j = u j)
    (j : Nat) (inside : j < n+1) : paletteWord over undo w v j = v j := by
  apply injective
  calc
    embed (paletteWord over undo w v j) = paletteWord otherOver otherUndo w (embed ∘ v) j :=
      congrFun (paletteWord_map over undo otherOver otherUndo embed mapsOver mapsUndo w v) j
    _ = paletteWord otherOver otherUndo w u j := paletteWord_congr otherOver otherUndo w _ _ same j inside
    _ = embed (v j) := (fixed j inside).trans (same j inside).symm

/-- An invariant label on a closed subpalette is constant along a knot
whose initial colors belong to that subpalette. -/
theorem paletteWord_label_constant_of_knot_on_palette {α β : Type} (over undo : α → α → α)
    (label : α → β) (allowed : α → Prop)
    (closedOver : ∀ x y, allowed x → allowed y → allowed (over x y))
    (closedUndo : ∀ x y, allowed x → allowed y → allowed (undo x y))
    (overSame : ∀ x y, allowed x → allowed y → label (over x y) = label x)
    (undoSame : ∀ x y, allowed x → allowed y → label (undo x y) = label x)
    {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) (v : Nat → α)
    (fixed : ∀ j < n+1, paletteWord over undo w v j = v j)
    (initial : ∀ j < n+1, allowed (v j)) (j : Nat) (inside : j < n+1) :
    label (v j) = label (v 0) := by
  let subOver (x y : Subtype allowed) : Subtype allowed :=
    ⟨over x.val y.val, closedOver x.val y.val x.property y.property⟩
  let subUndo (x y : Subtype allowed) : Subtype allowed :=
    ⟨undo x.val y.val, closedUndo x.val y.val x.property y.property⟩
  let u (k : Nat) : Subtype allowed :=
    if h : k < n+1 then ⟨v k, initial k h⟩ else ⟨v 0, initial 0 (Nat.zero_lt_succ n)⟩
  have same (k : Nat) (hk : k < n+1) : (u k).val = v k := by simp [u,hk]
  have fixedU : ∀ k < n+1, paletteWord subOver subUndo w u k = u k :=
    fixed_subpalette subOver subUndo over undo (fun x : Subtype allowed => x.val)
      (fun _ _ h => Subtype.ext h) (fun _ _ => rfl) (fun _ _ => rfl) w u v same fixed
  have constant : label (u j).val = label (u 0).val :=
    paletteWord_label_constant_of_knot subOver subUndo (fun c => label c.val)
      (fun x y => overSame x.val y.val x.property y.property)
      (fun x y => undoSame x.val y.val x.property y.property) knot u fixedU j inside
  exact (congrArg label (same j inside)).symm.trans
    (constant.trans (congrArg label (same 0 (Nat.zero_lt_succ n))))

namespace FourSymbols

namespace Transpositions

/-- The six unordered pairs, with complementary pairs adjacent. -/
def endpoints (color : Fin 6) : Fin 4 × Fin 4 :=
  (#v[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)] : Vector (Fin 4 × Fin 4) 6).get color

/-- The permutation exchanging the endpoints of a palette color. -/
def exchange (color : Fin 6) (x : Fin 4) : Fin 4 :=
  if x = (endpoints color).1 then (endpoints color).2
  else if x = (endpoints color).2 then (endpoints color).1 else x

private def ofEndpoints (x y : Fin 4) : Fin 6 :=
  ((List.finRange 6).find? (fun c => endpoints c == (x,y) || endpoints c == (y,x))).getD 0

/-- Conjugate the first transposition by the second. -/
def over (x y : Fin 6) : Fin 6 :=
  ofEndpoints (exchange y (endpoints x).1) (exchange y (endpoints x).2)

/-- The complementary pair index is a Fox color modulo three. -/
def quotient (x : Fin 6) : Fin 3 := Fin.ofNat 3 (x.val/2)

theorem exchange_over (x y : Fin 6) (j : Fin 4) :
    exchange (over x y) j = exchange y (exchange x (exchange y j)) := by
  revert x y j
  decide +kernel

theorem exchange_of_endpoints (x y : Fin 4) (different : x ≠ y) (z : Fin 4) :
    exchange (ofEndpoints x y) z = if z = x then y else if z = y then x else z := by
  revert x y different z
  decide +kernel

theorem quotient_over (x y : Fin 6) : quotient (over x y) = 2*quotient y-quotient x := by
  revert x y
  decide +kernel

theorem over_eq_of_quotient_eq (x y : Fin 6) (same : quotient x = quotient y) : over x y = x := by
  revert x y same
  decide +kernel

/-- A fixed transposition coloring on four symbols is constant for every
unit-Jones knot. -/
theorem constant_of_unitJones {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (v : Nat → Fin 6) (fixed : ∀ j < n+1, paletteWord over over w v j = v j)
    (j : Nat) (inside : j < n+1) : v j = v 0 :=
  paletteWord_constant_of_foxQuotient over over quotient quotient_over quotient_over
    over_eq_of_quotient_eq over_eq_of_quotient_eq knot unit v fixed j inside

end Transpositions

namespace FourCycles

private def tables : Vector (Vector (Fin 4) 4) 6 :=
  #v[#v[1,2,3,0], #v[3,0,1,2], #v[1,3,0,2], #v[2,0,3,1], #v[2,3,1,0], #v[3,2,0,1]]

/-- The six four-cycles, with each inverse pair adjacent. -/
def permute (color : Fin 6) (j : Fin 4) : Fin 4 := (tables.get color).get j

/-- Reverse the orientation of a four-cycle. -/
def inverse (color : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (if color.val % 2 = 0 then color.val+1 else color.val-1)

theorem permute_inverse (color : Fin 6) (j : Fin 4) :
    permute (inverse color) (permute color j) = j := by
  revert color j
  decide +kernel

private def ofPermutation (p : Fin 4 → Fin 4) : Fin 6 :=
  ((List.finRange 6).find? (fun c => decide (∀ j, permute c j = p j))).getD 0

/-- Right conjugation of four-cycles. -/
def over (x y : Fin 6) : Fin 6 :=
  ofPermutation (permute (inverse y) ∘ permute x ∘ permute y)

/-- Conjugate using the inverse of the right-hand color. -/
def undo (x y : Fin 6) : Fin 6 := over x (inverse y)

theorem permute_over (x y : Fin 6) (j : Fin 4) :
    permute (over x y) j = permute (inverse y) (permute x (permute y j)) := by
  revert x y j
  decide +kernel

theorem permute_undo (x y : Fin 6) (j : Fin 4) :
    permute (undo x y) j = permute y (permute x (permute (inverse y) j)) := by
  revert x y j
  decide +kernel

/-- Every cycle `(0 x y z)` with four distinct symbols has a palette color. -/
theorem covers_fourCycle (x y z : Fin 4)
    (distinct : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ∃ c : Fin 6, ∀ j, permute c j =
      if j = 0 then x else if j = x then y else if j = y then z else 0 := by
  revert x y z distinct
  decide +kernel

/-- The inverse-pair index is a Fox color modulo three. -/
def quotient (x : Fin 6) : Fin 3 := Fin.ofNat 3 (x.val/2)

theorem quotient_over (x y : Fin 6) : quotient (over x y) = 2*quotient y-quotient x := by
  revert x y
  decide +kernel

theorem quotient_undo (x y : Fin 6) : quotient (undo x y) = 2*quotient y-quotient x := by
  revert x y
  decide +kernel

theorem over_eq_of_quotient_eq (x y : Fin 6) (same : quotient x = quotient y) : over x y = x := by
  revert x y same
  decide +kernel

theorem undo_eq_of_quotient_eq (x y : Fin 6) (same : quotient x = quotient y) : undo x y = x := by
  revert x y same
  decide +kernel

/-- A fixed four-cycle coloring is constant for every unit-Jones knot. -/
theorem constant_of_unitJones {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (v : Nat → Fin 6) (fixed : ∀ j < n+1, paletteWord over undo w v j = v j)
    (j : Nat) (inside : j < n+1) : v j = v 0 :=
  paletteWord_constant_of_foxQuotient over undo quotient quotient_over quotient_undo
    over_eq_of_quotient_eq undo_eq_of_quotient_eq knot unit v fixed j inside

end FourCycles

namespace DoubleTranspositions

/-- The three products of disjoint transpositions on four symbols. -/
def permute (color : Fin 3) (j : Fin 4) : Fin 4 :=
  ((#v[#v[1,0,3,2], #v[2,3,0,1], #v[3,2,1,0]] : Vector (Vector (Fin 4) 4) 3).get color).get j

/-- Conjugation on this palette fixes its first argument. -/
def over (x _ : Fin 3) : Fin 3 := x

theorem permute_over (x y : Fin 3) (j : Fin 4) :
    permute (over x y) j = permute y (permute x (permute y j)) := by
  revert x y j
  decide +kernel

/-- Every fixed double-transposition coloring of a knot is constant. -/
theorem constant_of_knot {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (v : Nat → Fin 3) (fixed : ∀ j < n+1, paletteWord over over w v j = v j)
    (j : Nat) (inside : j < n+1) : v j = v 0 :=
  paletteWord_constant_of_uniform over over (fun _ => ()) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) knot v (fun _ _ => rfl) fixed j inside

end DoubleTranspositions

namespace Permutations

/-- The five possible cycle shapes of a permutation of four symbols. -/
inductive Shape where
  | identity | transposition | doubleTransposition | threeCycle | fourCycle
  deriving DecidableEq

/-- The layout of the finite palette groups permutations by cycle shape. -/
def shape (color : Fin 24) : Shape :=
  if color.val = 0 then .identity
  else if color.val < 7 then .transposition
  else if color.val < 10 then .doubleTransposition
  else if color.val < 18 then .threeCycle
  else .fourCycle

private def threeCycles : Vector (Vector (Fin 4) 4) 8 :=
  #v[#v[0,2,3,1],#v[0,3,1,2],#v[2,1,3,0],#v[3,1,0,2],
     #v[1,3,2,0],#v[3,0,2,1],#v[1,2,0,3],#v[2,0,1,3]]

/-- The twenty-four permutations in the full palette. -/
def permute (color : Fin 24) (j : Fin 4) : Fin 4 :=
  match shape color with
  | .identity => j
  | .transposition => Transpositions.exchange (Fin.ofNat 6 (color.val-1)) j
  | .doubleTransposition => DoubleTranspositions.permute (Fin.ofNat 3 (color.val-7)) j
  | .threeCycle => (threeCycles.get (Fin.ofNat 8 (color.val-10))).get j
  | .fourCycle => FourCycles.permute (Fin.ofNat 6 (color.val-18)) j

private def ofPermutation (p : Fin 4 → Fin 4) : Fin 24 :=
  ((List.finRange 24).find? fun c => decide (∀ j, permute c j = p j)).getD 0

/-- Inverse in the full palette. -/
def inverse (color : Fin 24) : Fin 24 :=
  ((List.finRange 24).find? fun c => decide (∀ j, permute c (permute color j) = j)).getD 0

/-- Right conjugation in the full palette. -/
def over (x y : Fin 24) : Fin 24 := ofPermutation (permute (inverse y) ∘ permute x ∘ permute y)

/-- Conjugate using the inverse of the right-hand color. -/
def undo (x y : Fin 24) : Fin 24 := over x (inverse y)

theorem permute_inverse (c : Fin 24) (j : Fin 4) :
    permute (inverse c) (permute c j) = j := by revert c j; decide +kernel

theorem permute_over (x y : Fin 24) (j : Fin 4) :
    permute (over x y) j = permute (inverse y) (permute x (permute y j)) := by
  revert x y j
  decide +kernel

theorem permute_undo (x y : Fin 24) (j : Fin 4) :
    permute (undo x y) j = permute y (permute x (permute (inverse y) j)) := by
  have inv : ∀ c : Fin 24, inverse (inverse c) = c := by decide +kernel
  simp only [undo, permute_over, inv]

theorem shape_over (x y : Fin 24) : shape (over x y) = shape x := by
  revert x y
  decide +kernel

theorem shape_undo (x y : Fin 24) : shape (undo x y) = shape x := shape_over x (inverse y)

/-- Every permutation of four symbols occurs in the full palette. -/
theorem covers_permutation (p : Fin 4 → Fin 4) (injective : Function.Injective p) :
    ∃ c : Fin 24, ∀ j, permute c j = p j := by
  have covers (a b c d : Fin 4) (distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
      ∃ z : Fin 24, permute z 0 = a ∧ permute z 1 = b ∧ permute z 2 = c ∧ permute z 3 = d := by
    revert a b c d distinct
    decide +kernel
  have diff (i j : Fin 4) (different : i ≠ j) : p i ≠ p j := fun same => different (injective same)
  obtain ⟨c,h₀,h₁,h₂,h₃⟩ := covers (p 0) (p 1) (p 2) (p 3)
    ⟨diff 0 1 (by decide),diff 0 2 (by decide),diff 0 3 (by decide),
      diff 1 2 (by decide),diff 1 3 (by decide),diff 2 3 (by decide)⟩
  refine ⟨c,fun j => ?_⟩
  have all : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +kernel
  rcases all j with rfl | rfl | rfl | rfl <;> assumption

/-- A forward table uniquely determines a full-palette color. -/
theorem permute_ext {a b : Fin 24} (same : ∀ j, permute a j = permute b j) : a = b := by
  revert a b same
  decide +kernel

/-- The three-cycle codes have order exactly three as permutations. -/
theorem permute_order_three (c : Fin 24) (three : shape c = .threeCycle) :
    (∃ j, permute c j ≠ j) ∧ ∀ j, permute c (permute c (permute c j)) = j := by
  revert c three
  decide +kernel

private def transpositionCode (c : Fin 6) : Fin 24 := Fin.ofNat 24 (1+c.val)
private def doubleCode (c : Fin 3) : Fin 24 := Fin.ofNat 24 (7+c.val)
private def fourCycleCode (c : Fin 6) : Fin 24 := Fin.ofNat 24 (18+c.val)

private theorem transpositionCode_injective : Function.Injective transpositionCode := by
  unfold Function.Injective
  decide +kernel

private theorem doubleCode_injective : Function.Injective doubleCode := by
  unfold Function.Injective
  decide +kernel

private theorem fourCycleCode_injective : Function.Injective fourCycleCode := by
  unfold Function.Injective
  decide +kernel

private theorem transpositionCode_over (a b : Fin 6) :
    transpositionCode (Transpositions.over a b) = over (transpositionCode a) (transpositionCode b) := by
  revert a b
  decide +kernel

private theorem transpositionCode_undo (a b : Fin 6) :
    transpositionCode (Transpositions.over a b) = undo (transpositionCode a) (transpositionCode b) := by
  revert a b
  decide +kernel

private theorem doubleCode_over (a b : Fin 3) :
    doubleCode (DoubleTranspositions.over a b) = over (doubleCode a) (doubleCode b) := by
  revert a b
  decide +kernel

private theorem doubleCode_undo (a b : Fin 3) :
    doubleCode (DoubleTranspositions.over a b) = undo (doubleCode a) (doubleCode b) := by
  revert a b
  decide +kernel

private theorem fourCycleCode_over (a b : Fin 6) :
    fourCycleCode (FourCycles.over a b) = over (fourCycleCode a) (fourCycleCode b) := by
  revert a b
  decide +kernel

private theorem fourCycleCode_undo (a b : Fin 6) :
    fourCycleCode (FourCycles.undo a b) = undo (fourCycleCode a) (fourCycleCode b) := by
  revert a b
  decide +kernel

/-- A nonconstant fixed permutation coloring of a unit-Jones knot on
four symbols uses three-cycles. -/
theorem threeCycles_of_nonconstant_of_unitJones {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (v : Nat → Fin 24) (fixed : ∀ j < n+1, paletteWord over undo w v j = v j)
    (j : Nat) (inside : j < n+1) (different : v j ≠ v 0) :
    ∀ k < n+1, shape (v k) = .threeCycle := by
  have same := paletteWord_label_constant_of_knot over undo shape shape_over shape_undo knot v fixed
  have first : shape (v 0) = .threeCycle := by
    cases classEq : shape (v 0)
    case identity =>
      have unique : ∀ c : Fin 24, shape c = .identity → c = 0 := by decide +kernel
      exact (different ((unique _ ((same j inside).trans classEq)).trans
        (unique _ classEq).symm)).elim
    case transposition =>
      let u (k : Nat) : Fin 6 := Fin.ofNat 6 ((v k).val-1)
      have restore : ∀ c : Fin 24, shape c = .transposition →
          transpositionCode (Fin.ofNat 6 (c.val-1)) = c := by decide +kernel
      have corresponds (k : Nat) (hk : k < n+1) : transpositionCode (u k) = v k :=
        restore _ ((same k hk).trans classEq)
      have fixedU := fixed_subpalette Transpositions.over Transpositions.over over undo
        transpositionCode transpositionCode_injective transpositionCode_over transpositionCode_undo
        w u v corresponds fixed
      have constant := Transpositions.constant_of_unitJones knot unit u fixedU j inside
      exact (different ((corresponds j inside).symm.trans
        ((congrArg transpositionCode constant).trans (corresponds 0 (Nat.zero_lt_succ n))))).elim
    case doubleTransposition =>
      let u (k : Nat) : Fin 3 := Fin.ofNat 3 ((v k).val-7)
      have restore : ∀ c : Fin 24, shape c = .doubleTransposition →
          doubleCode (Fin.ofNat 3 (c.val-7)) = c := by decide +kernel
      have corresponds (k : Nat) (hk : k < n+1) : doubleCode (u k) = v k :=
        restore _ ((same k hk).trans classEq)
      have fixedU := fixed_subpalette DoubleTranspositions.over DoubleTranspositions.over over undo
        doubleCode doubleCode_injective doubleCode_over doubleCode_undo w u v corresponds fixed
      have constant := DoubleTranspositions.constant_of_knot knot u fixedU j inside
      exact (different ((corresponds j inside).symm.trans
        ((congrArg doubleCode constant).trans (corresponds 0 (Nat.zero_lt_succ n))))).elim
    case threeCycle => rfl
    case fourCycle =>
      let u (k : Nat) : Fin 6 := Fin.ofNat 6 ((v k).val-18)
      have restore : ∀ c : Fin 24, shape c = .fourCycle →
          fourCycleCode (Fin.ofNat 6 (c.val-18)) = c := by decide +kernel
      have corresponds (k : Nat) (hk : k < n+1) : fourCycleCode (u k) = v k :=
        restore _ ((same k hk).trans classEq)
      have fixedU := fixed_subpalette FourCycles.over FourCycles.undo over undo fourCycleCode
        fourCycleCode_injective fourCycleCode_over fourCycleCode_undo w u v corresponds fixed
      have constant := FourCycles.constant_of_unitJones knot unit u fixedU j inside
      exact (different ((corresponds j inside).symm.trans
        ((congrArg fourCycleCode constant).trans (corresponds 0 (Nat.zero_lt_succ n))))).elim
  exact fun k hk => (same k hk).trans first

end Permutations

end FourSymbols

end Jones.TemperleyLiebZero.Tensor
