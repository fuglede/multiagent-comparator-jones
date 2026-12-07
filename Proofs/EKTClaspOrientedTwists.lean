import Proofs.EKTClaspFullRank

/-!
The twist blocks contribute linearly to oriented writhe once their parities
and the top directions of the four clasp strands are specified.
-/

namespace Jones.EKT

open Jones.TwoPassTrace

abbrev ClaspDirections := Fin 4 → Bool

/-- Swap the two directions on the crossed strands, where true points down. -/
def crossDirections (d : ClaspDirections) (gap : Fin 3) : ClaspDirections :=
  fun j => if j = gap.castSucc then d gap.succ else if j = gap.succ then d gap.castSucc else d j

private theorem left_ne_right (gap : Fin 3) : gap.castSucc ≠ gap.succ := by
  intro h
  have values := congrArg Fin.val h
  change gap.val = gap.val + 1 at values
  omega

@[simp] private theorem crossDirections_left (d : ClaspDirections) (gap : Fin 3) :
    crossDirections d gap gap.castSucc = d gap.succ := by
  simp [crossDirections]

@[simp] private theorem crossDirections_right (d : ClaspDirections) (gap : Fin 3) :
    crossDirections d gap gap.succ = d gap.castSucc := by
  simp [crossDirections, Ne.symm (left_ne_right gap)]

@[simp] private theorem crossDirections_twice (d : ClaspDirections) (gap : Fin 3) :
    crossDirections (crossDirections d gap) gap = d := by
  funext j
  by_cases left : j = gap.castSucc
  · subst j
    simp
  by_cases right : j = gap.succ
  · subst j
    simp
  simp [crossDirections, left, right]

/-- Orienting just one of the two strands against the downward reference negates the sign. -/
def orientedTwistFactor (d : ClaspDirections) (gap : Fin 3) : Int :=
  if d gap.castSucc = d gap.succ then 1 else -1

@[simp] private theorem orientedTwistFactor_cross (d : ClaspDirections) (gap : Fin 3) :
    orientedTwistFactor (crossDirections d gap) gap = orientedTwistFactor d gap := by
  simp [orientedTwistFactor, eq_comm]

private theorem orientStep_eq (w : Int) (d : ClaspDirections) (gap : Fin 3) (s : Sign) :
    orientStep (w,d) ⟨gap,s⟩ =
      (w + orientedTwistFactor d gap * s.exponent, crossDirections d gap) := by
  apply Prod.ext
  · by_cases h : d gap.castSucc = d gap.succ <;> simp [orientStep, orientedTwistFactor, h]
  · rfl

/-- With even net twist the block preserves directions. With odd net twist it
swaps them, regardless of the signs or length of the block. -/
def twistDirections (d : ClaspDirections) (gap : Fin 3) (netTwist : Int) : ClaspDirections :=
  if netTwist % 2 = 0 then d else crossDirections d gap

private theorem twistDirections_addSign (d : ClaspDirections) (gap : Fin 3) (n : Int) (s : Sign) :
    twistDirections (crossDirections d gap) gap n = twistDirections d gap (s.exponent + n) := by
  have parity : (s.exponent + n) % 2 = 0 ↔ n % 2 ≠ 0 := by
    cases s <;> simp only [Sign.exponent] <;> omega
  by_cases even : n % 2 = 0 <;> simp [twistDirections, parity, even]

theorem orient_twistBlock (gap : Fin 3) (signs : List Sign) (w : Int) (d : ClaspDirections) :
    (twistBlock gap signs).foldl orientStep (w,d) =
      (w + orientedTwistFactor d gap * twistWrithe signs, twistDirections d gap (twistWrithe signs)) := by
  induction signs generalizing w d with
  | nil => simp [twistBlock, twistWrithe, twistDirections]
  | cons s tail ih =>
    change (twistBlock gap tail).foldl orientStep (orientStep (w,d) ⟨gap,s⟩) =
      (w + orientedTwistFactor d gap * (s.exponent + twistWrithe tail),
        twistDirections d gap (s.exponent + twistWrithe tail))
    rw [orientStep_eq, ih, orientedTwistFactor_cross, twistDirections_addSign, Int.mul_add, Int.add_assoc]

/-- Writhe and directions obtained by sweeping the clasp strands from top to bottom. -/
def orientClaspWord (word : BraidWord 3) (d : ClaspDirections) : Int × ClaspDirections :=
  word.foldl orientStep (0,d)

private theorem orientClaspWord_offset (word : BraidWord 3) (w : Int) (d : ClaspDirections) :
    word.foldl orientStep (w,d) = (w + (orientClaspWord word d).1, (orientClaspWord word d).2) := by
  induction word generalizing w d with
  | nil => simp [orientClaspWord]
  | cons c tail ih =>
    obtain ⟨gap,s⟩ := c
    simp only [orientClaspWord, List.foldl_cons, orientStep_eq]
    rw [ih, ih]
    simp only [Int.zero_add, Int.add_assoc]

/-- Directions seen just before each of the three blocks and after the clasp. -/
def TripleTwistClasp.twistEntryDirections (clasp : TripleTwistClasp) (d : ClaspDirections)
    (a b c : Int) : ClaspDirections × ClaspDirections × ClaspDirections × ClaspDirections :=
  let first := (orientClaspWord clasp.front d).2
  let second := (orientClaspWord clasp.between (twistDirections first clasp.firstGap a)).2
  let third := (orientClaspWord clasp.following (twistDirections second clasp.secondGap b)).2
  let bottom := (orientClaspWord clasp.tail (twistDirections third clasp.thirdGap c)).2
  (first,second,third,bottom)

/-- Affine clasp writhe, with any closure contribution determined by the two ends. -/
def TripleTwistClasp.orientedWritheForm (clasp : TripleTwistClasp) (d : ClaspDirections)
    (closureWrithe : ClaspDirections → ClaspDirections → Int) (a b c : Int) : TwistEquation :=
  let (first,second,third,bottom) := clasp.twistEntryDirections d a b c
  ⟨orientedTwistFactor first clasp.firstGap, orientedTwistFactor second clasp.secondGap,
    orientedTwistFactor third clasp.thirdGap,
    (orientClaspWord clasp.front d).1 +
      (orientClaspWord clasp.between (twistDirections first clasp.firstGap a)).1 +
      (orientClaspWord clasp.following (twistDirections second clasp.secondGap b)).1 +
      (orientClaspWord clasp.tail (twistDirections third clasp.thirdGap c)).1 + closureWrithe d bottom⟩

theorem TripleTwistClasp.twistEntryDirections_congr (clasp : TripleTwistClasp) (d : ClaspDirections)
    {a b c a' b' c' : Int} (ha : a % 2 = a' % 2) (hb : b % 2 = b' % 2) (hc : c % 2 = c' % 2) :
    clasp.twistEntryDirections d a b c = clasp.twistEntryDirections d a' b' c' := by
  simp [TripleTwistClasp.twistEntryDirections, twistDirections, ha, hb, hc]

theorem TripleTwistClasp.orientedWritheForm_congr (clasp : TripleTwistClasp) (d : ClaspDirections)
    (closureWrithe : ClaspDirections → ClaspDirections → Int)
    {a b c a' b' c' : Int} (ha : a % 2 = a' % 2) (hb : b % 2 = b' % 2) (hc : c % 2 = c' % 2) :
    clasp.orientedWritheForm d closureWrithe a b c = clasp.orientedWritheForm d closureWrithe a' b' c' := by
  simp [TripleTwistClasp.orientedWritheForm, TripleTwistClasp.twistEntryDirections, twistDirections, ha, hb, hc]

theorem TripleTwistClasp.orientClaspWord_eq (clasp : TripleTwistClasp) (d : ClaspDirections)
    (closureWrithe : ClaspDirections → ClaspDirections → Int) (left middle right : List Sign)
    (a b c : Int) (ha : twistWrithe left % 2 = a % 2) (hb : twistWrithe middle % 2 = b % 2)
    (hc : twistWrithe right % 2 = c % 2) :
    let oriented := orientClaspWord (clasp.word left middle right) d
    oriented.2 = (clasp.twistEntryDirections d a b c).2.2.2 ∧
      oriented.1 + closureWrithe d oriented.2 =
        (clasp.orientedWritheForm d closureWrithe a b c).value
          (twistWrithe left) (twistWrithe middle) (twistWrithe right) := by
  rw [← clasp.twistEntryDirections_congr d ha hb hc, ← clasp.orientedWritheForm_congr d closureWrithe ha hb hc]
  simp only [orientClaspWord, TripleTwistClasp.word, List.foldl_append]
  rw [orient_twistBlock, orientClaspWord_offset, orient_twistBlock, orientClaspWord_offset,
    orient_twistBlock, orientClaspWord_offset]
  unfold TripleTwistClasp.orientedWritheForm TripleTwistClasp.twistEntryDirections
  constructor
  · rfl
  · simp only [TwistEquation.value]
    unfold orientClaspWord
    omega

open DirectedCutComponents ResolutionComponents SmoothingBlockReduction

/-- Each box pairs its western ports with one another, and likewise its eastern ports. -/
abbrev claspEndsPair (d : ClaspDirections) : Prop :=
  d 0 = !(d 1) ∧ d 2 = !(d 3)

def claspPairedDirections (left right : Bool) : ClaspDirections :=
  fun i => if i = 0 then left else if i = 1 then !left else if i = 2 then right else !right

private theorem eq_claspPairedDirections (d : ClaspDirections) (h : claspEndsPair d) :
    d = claspPairedDirections (d 0) (d 2) := by
  funext i
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have bound := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases cases with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases indices with rfl | rfl | rfl | rfl
  · simp [claspPairedDirections]
  · have opposite := congrArg Bool.not h.1
    simpa [claspPairedDirections] using opposite.symm
  · simp [claspPairedDirections]
  · have opposite := congrArg Bool.not h.2
    simpa [claspPairedDirections] using opposite.symm

theorem claspEndsPair_reverse (d : ClaspDirections) (h : claspEndsPair d) :
    claspEndsPair (fun j => !(d j)) := by
  exact ⟨congrArg Bool.not h.1, congrArg Bool.not h.2⟩

/-- Two top directions represent all compatible top directions up to reversal. -/
theorem claspPairedDirections_complete (d : ClaspDirections) (h : claspEndsPair d) :
    ∃ other, d = claspPairedDirections true other ∨
      (fun j => !(d j)) = claspPairedDirections true other := by
  cases h₀ : d 0 with
  | false =>
    refine ⟨!(d 2), Or.inr ?_⟩
    simpa [h₀] using eq_claspPairedDirections (fun j => !(d j)) (claspEndsPair_reverse d h)
  | true =>
    exact ⟨d 2, Or.inl (h₀ ▸ eq_claspPairedDirections d h)⟩

-- Ports on the arc connecting the top pair, in both boxes.
private def topArcPorts : List Nat := [0,3,6,5,8,11,14,13,16,19,21,22]

-- Reference direction at each port for leftmost top and bottom directions both down.
private def referencePortDirections : List Bool :=
  [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true,false,true,true,false,true,false,false,false,true,true,true,true,false,false]

private def intoBox (top bottom : Bool) (port : Nat) : Bool :=
  let keep := if topArcPorts.contains port then top else bottom
  if keep then referencePortDirections[port]! else !referencePortDirections[port]!

private def exteriorPortDirection (top bottom : ClaspDirections) (v : Vertex) : Bool :=
  match v.1 with
  | 0 => top (Fin.ofNat 4 v.2)
  | 1 => !(bottom (Fin.ofNat 4 v.2))
  | 2 => intoBox (top 0) (bottom 0) v.2
  | _ => intoBox (top 2) (bottom 2) v.2

-- One row gives separate labels for the top and bottom attachments.
private def exteriorEdges : List Edge :=
  (claspDiagramEdges [⟨0,.positive⟩]).drop 4

private def placeExteriorVertex (height : Nat) (v : Vertex) : Vertex :=
  if v.1 = 0 then v else (height + (v.1 - 1),v.2)

private def placeExteriorEdge (height : Nat) (e : Edge) : Edge :=
  (placeExteriorVertex height e.1, placeExteriorVertex height e.2)

/-- The exterior wiring and attachment ports of the actual clasp at any height. -/
theorem claspDiagramEdges_eq_exterior (word : BraidWord 3) :
    claspDiagramEdges word = openEdges 0 (word.map fun c => (c.index,.crossed)) ++
      exteriorEdges.map (placeExteriorEdge word.length) := by
  simp only [claspDiagramEdges, List.append_assoc]
  rfl

/-- The box crossing reference strands carry the same labels at every height. -/
theorem claspTangleCrossings_eq_exterior (height : Nat) :
    claspTangleCrossings height = (claspTangleCrossings 1).map fun (u,v,s) =>
      (placeExteriorEdge height u, placeExteriorEdge height v,s) := by
  rfl

/-- Each wire and each crossing strand in the boxes can be oriented consistently
with the four clasp directions at the top and at the bottom. -/
theorem claspExterior_orientation (top bottom : ClaspDirections)
    (ht : claspEndsPair top) (hb : claspEndsPair bottom) :
    let into := exteriorPortDirection top bottom
    exteriorEdges.all (fun e => into e.1 != into e.2) = true ∧
      (claspTangleCrossings 1).all (fun (u,v,_) =>
        (into u.1 != into u.2) && (into v.1 != into v.2)) = true := by
  rw [eq_claspPairedDirections top ht, eq_claspPairedDirections bottom hb]
  cases top 0 <;> cases top 2 <;> cases bottom 0 <;> cases bottom 2 <;> decide +kernel

/-- Writhe of the actual two tangle boxes with the orientation induced by the
top and bottom clasp directions. Apply to directions satisfying claspEndsPair. -/
def claspBoxWrithe (top bottom : ClaspDirections) : Int :=
  let into := exteriorPortDirection top bottom
  ((claspTangleCrossings 1).map fun (u,v,s) =>
    if into u.1 = into v.1 then s.exponent else -s.exponent).sum

/-- Writhe of the oriented EKT diagram obtained by closing the clasp rows in the two boxes. -/
def orientedClaspWrithe (word : BraidWord 3) (top : ClaspDirections) : Int :=
  let oriented := orientClaspWord word top
  oriented.1 + claspBoxWrithe top oriented.2

/-- The actual oriented writhe is affine on each parity class of net twists. -/
theorem TripleTwistClasp.orientedClaspWrithe_eq (clasp : TripleTwistClasp) (top : ClaspDirections)
    (left middle right : List Sign) (a b c : Int)
    (ha : twistWrithe left % 2 = a % 2) (hb : twistWrithe middle % 2 = b % 2)
    (hc : twistWrithe right % 2 = c % 2) :
    orientedClaspWrithe (clasp.word left middle right) top =
      (clasp.orientedWritheForm top claspBoxWrithe a b c).value
        (twistWrithe left) (twistWrithe middle) (twistWrithe right) :=
  (clasp.orientClaspWord_eq top claspBoxWrithe left middle right a b c ha hb hc).2

private theorem crossDirections_reverse (d : ClaspDirections) (i : Fin 3) :
    crossDirections (fun j => !(d j)) i = fun j => !((crossDirections d i) j) := by
  funext j
  unfold crossDirections
  split <;> try rfl
  split <;> rfl

private theorem orientFold_reverse (word : BraidWord 3) (w : Int) (d : ClaspDirections) :
    word.foldl orientStep (w,fun j => !(d j)) =
      ((word.foldl orientStep (w,d)).1, fun j => !((word.foldl orientStep (w,d)).2 j)) := by
  induction word generalizing w d with
  | nil => rfl
  | cons c tail ih =>
    obtain ⟨i,s⟩ := c
    simp only [List.foldl_cons, orientStep_eq, orientedTwistFactor, Bool.not_inj_iff, crossDirections_reverse]
    exact ih _ _

theorem orientClaspWord_reverse (word : BraidWord 3) (top : ClaspDirections) :
    orientClaspWord word (fun i => !(top i)) =
      ((orientClaspWord word top).1,fun i => !((orientClaspWord word top).2 i)) :=
  orientFold_reverse word 0 top

private theorem exteriorPortDirection_reverse (top bottom : ClaspDirections) (v : Vertex) :
    exteriorPortDirection (fun j => !(top j)) (fun j => !(bottom j)) v =
      !(exteriorPortDirection top bottom v) := by
  have box (top bottom : Bool) (p : Nat) :
      intoBox (!top) (!bottom) p = !(intoBox top bottom p) := by
    cases top <;> cases bottom <;> simp only [intoBox, Bool.not_true, Bool.not_false] <;>
      cases topArcPorts.contains p <;> simp
  unfold exteriorPortDirection
  split
  · rfl
  · rfl
  · exact box _ _ _
  · exact box _ _ _

theorem claspBoxWrithe_reverse (top bottom : ClaspDirections) :
    claspBoxWrithe (fun j => !(top j)) (fun j => !(bottom j)) = claspBoxWrithe top bottom := by
  simp only [claspBoxWrithe, exteriorPortDirection_reverse, Bool.not_inj_iff]

/-- Reversing every strand direction preserves the oriented clasp writhe. -/
theorem orientedClaspWrithe_reverse (word : BraidWord 3) (top : ClaspDirections) :
    orientedClaspWrithe word (fun j => !(top j)) = orientedClaspWrithe word top := by
  unfold orientedClaspWrithe orientClaspWord
  rw [orientFold_reverse]
  exact congrArg (_ + ·) (claspBoxWrithe_reverse top _)

open SparseLaurent

/-- Jones coefficients using the writhe of the indicated EKT orientation. -/
def orientedClaspJones (word : BraidWord 3) (top : ClaspDirections) : Int → Int :=
  let w := orientedClaspWrithe word top
  coefficient (addShift [] (claspDiagramBracket word) (-3*w) (Khovanov.paritySign w))

theorem orientedClaspJones_reverse (word : BraidWord 3) (top : ClaspDirections) :
    orientedClaspJones word (fun j => !(top j)) = orientedClaspJones word top := by
  simp only [orientedClaspJones, orientedClaspWrithe_reverse]

/-- Solve one parity class using the affine writhe of the EKT orientation. -/
def TripleTwistClasp.orientedUnitTriplesInParity? (clasp : TripleTwistClasp)
    (top : ClaspDirections) (a b c : Int) : Option (List (Int × Int × Int)) :=
  clasp.unitTriplesInParityWithWrithe? a b c (clasp.orientedWritheForm top claspBoxWrithe a b c)

theorem TripleTwistClasp.oriented_unit_iff_mem (clasp : TripleTwistClasp)
    (hl : clasp.leftBox = tangleFiveOneTwo) (hr : clasp.rightBox = mirrorBracket tangleFiveOneTwo)
    (top : ClaspDirections) (left middle right : List Sign) (a b c : Int) (points : List (Int × Int × Int))
    (ha : twistWrithe left % 2 = a % 2) (hb : twistWrithe middle % 2 = b % 2)
    (hc : twistWrithe right % 2 = c % 2) (found : clasp.orientedUnitTriplesInParity? top a b c = some points) :
    orientedClaspJones (clasp.word left middle right) top = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  have classification := clasp.unit_iff_mem_unitTriplesInParityWithWrithe left middle right
    (clasp.orientedWritheForm top claspBoxWrithe a b c) a b c points ha hb hc found
  rw [← clasp.orientedClaspWrithe_eq top left middle right a b c ha hb hc] at classification
  simpa only [orientedClaspJones, TripleTwistClasp.normalized, claspDiagramBracket_eq, hl, hr] using classification

private def TripleTwistClasp.compatibleWrithe (clasp : TripleTwistClasp) (top : ClaspDirections)
    (p : Int × Int × Int) : Option TwistEquation :=
  let (a,b,c) := p
  let bottom := (clasp.twistEntryDirections top a b c).2.2.2
  if claspEndsPair bottom then some (clasp.orientedWritheForm top claspBoxWrithe a b c) else none

/-- Solve all parity classes whose bottom directions fit the boxes.
Choose top directions satisfying claspEndsPair. -/
def TripleTwistClasp.orientedUnitTriples? (clasp : TripleTwistClasp) (top : ClaspDirections) :
    Option (List (Int × Int × Int)) :=
  clasp.unitTriplesWithWrithe? (clasp.compatibleWrithe top)

theorem TripleTwistClasp.oriented_unit_iff_mem_unitTriples (clasp : TripleTwistClasp)
    (hl : clasp.leftBox = tangleFiveOneTwo) (hr : clasp.rightBox = mirrorBracket tangleFiveOneTwo)
    (top : ClaspDirections) (left middle right : List Sign) (points : List (Int × Int × Int))
    (bottomFits : claspEndsPair (orientClaspWord (clasp.word left middle right) top).2)
    (found : clasp.orientedUnitTriples? top = some points) :
    orientedClaspJones (clasp.word left middle right) top = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  let a := twistWrithe left % 2
  let b := twistWrithe middle % 2
  let c := twistWrithe right % 2
  have ha : twistWrithe left % 2 = a % 2 := by simp [a]
  have hb : twistWrithe middle % 2 = b % 2 := by simp [b]
  have hc : twistWrithe right % 2 = c % 2 := by simp [c]
  have ending := (clasp.orientClaspWord_eq top claspBoxWrithe left middle right a b c ha hb hc).1
  have selected : clasp.compatibleWrithe top (a,b,c) =
      some (clasp.orientedWritheForm top claspBoxWrithe a b c) := by
    simp only [TripleTwistClasp.compatibleWrithe, ← ending, ite_eq_left bottomFits]
  have classification := clasp.unit_iff_mem_unitTriplesWithWrithe left middle right _ _ points selected found
  rw [← clasp.orientedClaspWrithe_eq top left middle right a b c ha hb hc] at classification
  simpa only [orientedClaspJones, TripleTwistClasp.normalized, claspDiagramBracket_eq, hl, hr] using classification

private def topDirections (d₀ d₁ d₂ d₃ : Bool) : ClaspDirections :=
  fun i => [d₀,d₁,d₂,d₃][i.val]!

private theorem eq_topDirections (d : ClaspDirections) : d = topDirections (d 0) (d 1) (d 2) (d 3) := by
  funext i
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases i with rfl | rfl | rfl | rfl <;> rfl

private abbrev orientationAgrees (u v : BraidWord 3) (top : ClaspDirections) : Prop :=
  (orientClaspWord u top).1 = (orientClaspWord v top).1 ∧
    ∀ i : Fin 4, (orientClaspWord u top).2 i = (orientClaspWord v top).2 i

private theorem orientationAgrees.eq {u v : BraidWord 3} {top : ClaspDirections}
    (h : orientationAgrees u v top) : orientClaspWord u top = orientClaspWord v top :=
  Prod.ext h.1 (funext h.2)

private theorem orient_commute_check :
    ∀ (i j : Fin 3) (d₀ d₁ d₂ d₃ : Bool), i.val+1 < j.val →
      orientationAgrees [⟨i,.positive⟩,⟨j,.positive⟩] [⟨j,.positive⟩,⟨i,.positive⟩]
        (topDirections d₀ d₁ d₂ d₃) := by
  decide +kernel

private theorem orient_braid_check :
    ∀ (i j : Fin 3) (d₀ d₁ d₂ d₃ : Bool), i.val+1 = j.val →
      orientationAgrees [⟨i,.positive⟩,⟨j,.positive⟩,⟨i,.positive⟩] [⟨j,.positive⟩,⟨i,.positive⟩,⟨j,.positive⟩]
        (topDirections d₀ d₁ d₂ d₃) := by
  decide +kernel

private theorem orientClaspWord_context {u v : BraidWord 3}
    (h : ∀ d, orientClaspWord u d = orientClaspWord v d) (front back : BraidWord 3) (d : ClaspDirections) :
    orientClaspWord (front ++ u ++ back) d = orientClaspWord (front ++ v ++ back) d := by
  simp only [orientClaspWord,List.foldl_append]
  rcases state : front.foldl orientStep (0,d) with ⟨w,entered⟩
  rw [orientClaspWord_offset u w entered, orientClaspWord_offset v w entered, h entered]

private theorem orientClaspWord_eq_of_step {u v : BraidWord 3} (h : BraidStep u v) (d : ClaspDirections) :
    orientClaspWord u d = orientClaspWord v d := by
  induction h generalizing d with
  | cancel i s =>
    change (twistBlock i [s,s.flip]).foldl orientStep (0,d) = (0,d)
    rw [orient_twistBlock]
    cases s <;> simp [twistWrithe, twistDirections, Sign.flip, Sign.exponent]
  | commute i j apart =>
    have checked := (orient_commute_check i j (d 0) (d 1) (d 2) (d 3) apart).eq
    rw [← eq_topDirections d] at checked
    exact checked
  | braid i j adjacent =>
    have checked := (orient_braid_check i j (d 0) (d 1) (d 2) (d 3) adjacent).eq
    rw [← eq_topDirections d] at checked
    exact checked
  | context front back step ih => exact orientClaspWord_context ih front back d

/-- Artin moves preserve both the oriented writhe contribution and the
outgoing directions of the four clasp strands. -/
theorem orientClaspWord_eq_of_artin {u v : BraidWord 3} (h : SignedArtin.Equivalent u v) (top : ClaspDirections) :
    orientClaspWord u top = orientClaspWord v top := by
  induction h with
  | step h => exact orientClaspWord_eq_of_step h top
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem orientedClaspWrithe_eq_of_artin {u v : BraidWord 3} (h : SignedArtin.Equivalent u v) (top : ClaspDirections) :
    orientedClaspWrithe u top = orientedClaspWrithe v top := by
  simp only [orientedClaspWrithe, orientClaspWord_eq_of_artin h top]

/-- The oriented Jones coefficients of the clasp respect Artin moves of the
open four-strand word for any fixed choice of the top directions. -/
theorem orientedClaspJones_eq_of_artin {u v : BraidWord 3} (h : SignedArtin.Equivalent u v) (top : ClaspDirections) :
    orientedClaspJones u top = orientedClaspJones v top := by
  funext e
  simp only [orientedClaspJones, orientedClaspWrithe_eq_of_artin h top, coefficient_addShift,
    claspDiagramBracket_eq, claspBracketFor_eq_of_artin h]

end Jones.EKT
