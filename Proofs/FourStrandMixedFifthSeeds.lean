import Proofs.FourStrandFifthPowerUnknot
import Proofs.SignedArtinMoves

/-!
The first mixed-sign seeds of writhe five have one negative crossing
and six positive crossings. Two Laurent coefficients of the seed trace
suffice to reduce this case to positive seeds by signed Artin moves.
-/

namespace Jones.TL₄

open ArtinWord (Cyclic ofWord)
open SparseLaurent (coefficient)

private abbrev Reached (w : BraidWord 3) :=
  {v : BraidWord 3 // Cyclic (ofWord w) (ofWord v)}

private theorem cyclic_of_signedArtin {u v : BraidWord 3}
    (h : SignedArtin.Equivalent u v) : Cyclic (ofWord u) (ofWord v) := by
  have artin : ArtinEq u v := by
    induction h with
    | step move => exact .ofStep move
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
  rw [ArtinWord.ofWord_eq_iff.mpr artin]
  exact .refl _

private def rotate (cut : Nat) (w : BraidWord 3) : Reached w :=
  ⟨w.drop cut ++ w.take cut, by
    have h := Cyclic.cycle (ofWord (w.take cut)) (ofWord (w.drop cut))
    simpa only [← ArtinWord.ofWord_append, List.take_append_drop] using h⟩

private def cancelHead : (w : BraidWord 3) → Option (Reached w)
  | ⟨i,s⟩ :: ⟨j,t⟩ :: tail =>
    if h : i = j ∧ s.flip = t then
      some ⟨tail, by
        obtain ⟨rfl,rfl⟩ := h
        apply cyclic_of_signedArtin
        simpa only [List.nil_append, List.cons_append] using
          SignedArtin.Equivalent.step (BraidStep.context [] tail (BraidStep.cancel i s))⟩
    else none
  | _ => none

private def commuteHead : (w : BraidWord 3) → Option (Reached w)
  | ⟨i,s⟩ :: ⟨j,t⟩ :: tail =>
    if h : i.val + 1 < j.val ∨ j.val + 1 < i.val then
      some ⟨⟨j,t⟩ :: ⟨i,s⟩ :: tail, by
        apply cyclic_of_signedArtin
        simpa only [List.nil_append, List.cons_append] using (SignedArtin.commute_signed i j s t h).context [] tail⟩
    else none
  | _ => none

private def braidHead : (w : BraidWord 3) → Option (Reached w)
  | ⟨i,s⟩ :: ⟨j,t⟩ :: ⟨k,u⟩ :: tail =>
    if h : k = i ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) then
      (SignedArtin.braidReplacement i j s t u h.2).map fun replacement =>
        ⟨replacement.val ++ tail, by
          obtain ⟨rfl,_⟩ := h
          apply cyclic_of_signedArtin
          simpa only [List.nil_append, List.cons_append] using replacement.property.context [] tail⟩
    else none
  | _ => none

private abbrev PositiveFiveReached (w : BraidWord 3) :=
  {v : BraidWord 3 // Cyclic (ofWord w) (ofWord v) ∧ v.length = 5 ∧
    ∀ c ∈ v, c.sign = .positive}

private def reduceSeed : (fuel : Nat) → (w : BraidWord 3) → Option (PositiveFiveReached w)
  | 0, _ => none
  | fuel + 1, w =>
    let rotations := (List.range w.length).map (fun cut => rotate cut w)
    let shortened := rotations.findSome? fun r => do
      let v ← cancelHead r.val
      if h : v.val.length == 5 && v.val.all (fun c => c.sign == .positive) then
        let tests := Bool.and_eq_true_iff.mp h
        return ⟨v.val, r.property.trans v.property, beq_iff_eq.mp tests.1,
          fun c mem => beq_iff_eq.mp (List.all_eq_true.mp tests.2 c mem)⟩
      else none
    shortened.orElse fun _ => rotations.findSome? fun r =>
      let recurse (next : Option (Reached r.val)) : Option (PositiveFiveReached w) := do
        let v ← next
        let found ← reduceSeed fuel v.val
        return ⟨found.val, r.property.trans (v.property.trans found.property.1),
          found.property.2⟩
      (recurse (commuteHead r.val)).orElse fun _ => recurse (braidHead r.val)

private def negativeThenPositive (a : Fin 3) (tail : List (Fin 3)) : BraidWord 3 :=
  ⟨a,.negative⟩ :: tail.map (fun i => ⟨i,.positive⟩)

private def hasFixedColumn (indices : List (Fin 3)) : Bool :=
  (List.range 4).any fun x => ClosurePermutation.follow indices x == x

private theorem noFixedColumn_of_power_knot (indices : List (Fin 3))
    (knot : ClosurePermutation.cycleCount (List.replicate 5 indices).flatten = 1) :
    hasFixedColumn indices = false := by
  have none : ¬ hasFixedColumn indices = true := by
    intro h
    obtain ⟨x, range, fixed⟩ := List.any_eq_true.mp h
    have bound : x < 4 := List.mem_range.mp range
    have fixedSeed : ClosurePermutation.follow indices x = x := beq_iff_eq.mp fixed
    have fixedPower (n : Nat) : ClosurePermutation.follow (List.replicate n indices).flatten x = x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons]
        rw [show ∀ u v : List (Fin 3), ClosurePermutation.follow (u ++ v) x =
          ClosurePermutation.follow v (ClosurePermutation.follow u x) from fun _ _ => List.foldl_append]
        rw [fixedSeed, ih]
    let power := (List.replicate 5 indices).flatten
    have preserves (y : Nat) : ClosurePermutation.follow power y = x ↔ y = x := by
      constructor
      · intro same
        have left := ClosurePermutation.follow_reverse power y
        have right := ClosurePermutation.follow_reverse power x
        rw [same] at left
        rw [fixedPower 5] at right
        exact left.symm.trans right
      · rintro rfl
        exact fixedPower 5
    have connected := (ClosurePermutation.cycleCount_one_iff _).mp knot
      ⟨x,bound⟩ ⟨(x+1)%4,Nat.mod_lt _ (by decide)⟩
    have other := (connected.invariant (p := fun y => y = x) preserves).mp (rfl : x = x)
    change (x+1)%4 = x at other
    omega
  cases h : hasFixedColumn indices
  · rfl
  · exact (none h).elim

private def reducibleCase (a b c d e f g : Fin 3) : Bool :=
  let w := negativeThenPositive a [b,c,d,e,f,g]
  (reduceSeed 1 w).isSome || hasFixedColumn [a,b,c,d,e,f,g] ||
    coefficient (standardTracePolynomial w) 0 % 5 != 0 ||
    coefficient (standardTracePolynomial w) 1 % 5 != 0 ||
    (reduceSeed 5 w).isSome

private def indices : List (Fin 3) := [0,1,2]

private theorem mem_indices (i : Fin 3) : i ∈ indices := by
  match i with
  | ⟨0,_⟩ => decide +kernel +revert
  | ⟨1,_⟩ => decide +kernel +revert
  | ⟨2,_⟩ => decide +kernel +revert

private def checkCases (a b : Fin 3) : Bool :=
  indices.all fun c => indices.all fun d => indices.all fun e => indices.all fun f =>
    indices.all fun g => reducibleCase a b c d e f g

private theorem checkFirstIndices (a b : Fin 3) : checkCases a b = true := by
  match a, b with
  | ⟨0,_⟩, ⟨0,_⟩ =>
    change checkCases 0 0 = true
    decide +kernel
  | ⟨0,_⟩, ⟨1,_⟩ =>
    change checkCases 0 1 = true
    decide +kernel
  | ⟨0,_⟩, ⟨2,_⟩ =>
    change checkCases 0 2 = true
    decide +kernel
  | ⟨1,_⟩, ⟨0,_⟩ =>
    change checkCases 1 0 = true
    decide +kernel
  | ⟨1,_⟩, ⟨1,_⟩ =>
    change checkCases 1 1 = true
    decide +kernel
  | ⟨1,_⟩, ⟨2,_⟩ =>
    change checkCases 1 2 = true
    decide +kernel
  | ⟨2,_⟩, ⟨0,_⟩ =>
    change checkCases 2 0 = true
    decide +kernel
  | ⟨2,_⟩, ⟨1,_⟩ =>
    change checkCases 2 1 = true
    decide +kernel
  | ⟨2,_⟩, ⟨2,_⟩ =>
    change checkCases 2 2 = true
    decide +kernel

private theorem detectNegativeThenPositive (a b c d e f g : Fin 3)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2)
      (List.replicate 5 (negativeThenPositive a [b,c,d,e,f,g])).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2)
      (List.replicate 5 (negativeThenPositive a [b,c,d,e,f,g])).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2)
      (List.replicate 5 (negativeThenPositive a [b,c,d,e,f,g])).flatten⟩ := by
  let w := negativeThenPositive a [b,c,d,e,f,g]
  have untwisted := (addSignedFullTwists_isKnot_iff (-2) (List.replicate 5 w).flatten).mp knot
  have cycles : ClosurePermutation.cycleCount (List.replicate 5 [a,b,c,d,e,f,g]).flatten = 1 := by
    change componentCount (((List.replicate 5 w).flatten).map
      (fun c => (c.index, Routing.crossed))) = 1 at untwisted
    rw [ClosurePermutation.componentCount_eq_cycleCount] at untwisted
    exact untwisted
  have traceResidue := normalized_fifthPower_seedTrace_residues w 1 (Or.inl rfl) knot unit rfl
  have zero : coefficient (standardTracePolynomial w) 0 % 5 = 0 := by
    have div := (traceResidue 0).1
    change (5 : Int) ∣ coefficient (standardTracePolynomial w) 0 + 0 at div
    omega
  have one : coefficient (standardTracePolynomial w) 1 % 5 = 0 := by
    have div := (traceResidue 1).1
    change (5 : Int) ∣ coefficient (standardTracePolynomial w) 1 + 0 at div
    omega
  have checked := checkFirstIndices a b
  unfold checkCases at checked
  simp only [List.all_eq_true] at checked
  have reduces := checked c (mem_indices c) d (mem_indices d) e (mem_indices e)
    f (mem_indices f) g (mem_indices g)
  change ((reduceSeed 1 w).isSome || hasFixedColumn [a,b,c,d,e,f,g] ||
    coefficient (standardTracePolynomial w) 0 % 5 != 0 ||
    coefficient (standardTracePolynomial w) 1 % 5 != 0 ||
    (reduceSeed 5 w).isSome) = true at reduces
  simp only [noFixedColumn_of_power_knot _ cycles, zero, one, bne_self_eq_false, Bool.or_false] at reduces
  have found : (reduceSeed 1 w).isSome = true ∨ (reduceSeed 5 w).isSome = true :=
    Bool.or_eq_true_iff.mp reduces
  have reduces : ((reduceSeed 1 w).orElse (fun _ => reduceSeed 5 w)).isSome = true := by
    cases h : reduceSeed 1 w <;> simp_all
  obtain ⟨result, _⟩ := Option.isSome_iff_exists.mp reduces
  obtain ⟨v, rotation, length, positive⟩ := result
  have negative : negativeCrossingCount v = 0 := List.countP_eq_zero.mpr fun c mem => by
    simp [positive c mem]
  have wr : writhe v = 5 * Sign.positive.exponent := by
    have hw := writhe_eq_crossingCounts v
    have hl := length_eq_crossingCounts v
    simp only [Sign.exponent]
    omega
  have move := signedFullTwist_power_markov_of_cyclic rotation (-2) 5
  have targetKnot := (Khovanov.Reduction.isKnot_markov move).mp knot
  have targetUnit := (jonesCoefficient_markov move).symm.trans unit
  exact move.trans (signedFifthPower_isUnknot_of_uniformSeed .positive v wr positive targetKnot targetUnit)

private theorem indices_length_six (w : List (Fin 3)) (len : w.length = 6) :
    ∃ a b c d e f : Fin 3, w = [a,b,c,d,e,f] := by
  rcases w with (_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,tail⟩⟩⟩⟩⟩⟩⟩)
  all_goals simp only [List.length_nil,List.length_cons] at len
  all_goals try omega
  exact ⟨a,b,c,d,e,f,rfl⟩

private theorem all_positive_of_count (w : BraidWord 3) (count : negativeCrossingCount w = 0) :
    ∀ c ∈ w, Crossing.sign c = .positive := by
  intro c mem
  have avoids := List.countP_eq_zero.mp count c mem
  cases h : c.sign <;> simp [h] at avoids ⊢

private theorem detectShortPositiveWrithe (seed : BraidWord 3) (wr : writhe seed = 5)
    (length : seed.length ≤ 7)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 seed).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 seed).flatten⟩ =
      oneCoefficient) : IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 seed).flatten⟩ := by
  have hw := writhe_eq_crossingCounts seed
  have hl := length_eq_crossingCounts seed
  by_cases zero : negativeCrossingCount seed = 0
  · exact signedFifthPower_isUnknot_of_uniformSeed .positive seed wr
      (all_positive_of_count seed zero) knot unit
  have count : negativeCrossingCount seed = 1 := by omega
  have seven : seed.length = 7 := by omega
  have memNeg : ∃ c ∈ seed, c.sign == .negative :=
    List.countP_pos_iff.mp (by change 0 < negativeCrossingCount seed; omega)
  obtain ⟨⟨a,s⟩,mem,sign⟩ := memNeg
  have hsign : s = .negative := beq_iff_eq.mp sign
  subst s
  obtain ⟨front,back,rfl,_⟩ := List.eq_append_cons_of_mem mem
  have tailCount : negativeCrossingCount (back ++ front) = 0 := by
    have total : negativeCrossingCount front + (negativeCrossingCount back + 1) = 1 := by
      simpa [negativeCrossingCount] using count
    change List.countP (fun c : Crossing 3 => c.sign == .negative) (back ++ front) = 0
    rw [List.countP_append]
    change negativeCrossingCount back + negativeCrossingCount front = 0
    omega
  have tailLength : (back ++ front).length = 6 := by
    simp only [List.length_append, List.length_cons] at seven ⊢
    omega
  let indices := (back ++ front).map Crossing.index
  obtain ⟨b,c,d,e,f,g,shape⟩ := indices_length_six indices (by simpa [indices] using tailLength)
  have tailEq : indices.map (fun i => (⟨i,.positive⟩ : Crossing 3)) = back ++ front := by
    change ((back ++ front).map Crossing.index).map _ = back ++ front
    rw [List.map_map]
    calc
      _ = (back ++ front).map id := by
        apply List.map_congr_left
        intro x hx
        obtain ⟨i,t⟩ := x
        have ht : t = .positive := all_positive_of_count (back ++ front) tailCount _ hx
        subst t
        rfl
      _ = _ := List.map_id _
  have move := Cyclic.cycle (ofWord front) (ofWord (⟨a,.negative⟩ :: back))
  rw [← ArtinWord.ofWord_append, ← ArtinWord.ofWord_append] at move
  change Cyclic (ofWord (front ++ ⟨a,.negative⟩ :: back))
    (ofWord (⟨a,.negative⟩ :: (back ++ front))) at move
  rw [← tailEq, shape] at move
  have markov := signedFullTwist_power_markov_of_cyclic move (-2) 5
  exact markov.trans (detectNegativeThenPositive a b c d e f g
    ((Khovanov.Reduction.isKnot_markov markov).mp knot)
    ((jonesCoefficient_markov markov).symm.trans unit))

/-- Normalized fifth powers with unit Jones polynomial have unknot
closure whenever the seed has at most seven crossings. -/
theorem signedFifthPower_isUnknot_of_shortSeed
    (s : Sign) (seed : BraidWord 3) (wr : writhe seed = 5*s.exponent)
    (length : seed.length ≤ 7) :
    let closure : Braid := ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 seed).flatten⟩
    IsKnot closure → jonesCoefficient closure = oneCoefficient → IsUnknot closure := by
  cases s
  · exact detectShortPositiveWrithe seed wr length
  · let mirrorSeed := seed.map Crossing.mirror
    let power := (List.replicate 5 seed).flatten
    let original : Braid := ⟨3,addSignedFullTwists 2 power⟩
    let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 mirrorSeed).flatten⟩
    change IsKnot original → jonesCoefficient original = oneCoefficient → IsUnknot original
    intro knot unit
    have powerMirror : power.map Crossing.mirror = (List.replicate 5 mirrorSeed).flatten := by
      simp [power, mirrorSeed]
    have move : MarkovEquivalent original.mirror target := by
      have replay := (mirror_doubleFullTwist power).markov
      rw [powerMirror] at replay
      exact replay
    have mirrorKnot : IsKnot original.mirror :=
      (Khovanov.MirrorCube.mirror_knot original).mpr knot
    have mirrorUnit : jonesCoefficient original.mirror = oneCoefficient := by
      funext j
      change jonesCoefficient ⟨3, original.word.map (fun x => ⟨x.index,x.sign.flip⟩)⟩ j =
        oneCoefficient j
      rw [ThreeStrand.jonesCoefficient_mirror, show (⟨3,original.word⟩ : Braid) = original from rfl, unit]
      simp [oneCoefficient]
    have mirrorWrithe : writhe mirrorSeed = 5 := by
      have flipWrithe (w : BraidWord 3) : writhe (w.map Crossing.mirror) = -writhe w := by
        induction w with
        | nil => rfl
        | cons c w ih =>
          change (Crossing.mirror c).sign.exponent + writhe (w.map Crossing.mirror) =
            -(c.sign.exponent + writhe w)
          rw [ih]
          cases hc : c.sign <;> simp only [Crossing.mirror, hc, Sign.flip, Sign.exponent] <;> omega
      rw [flipWrithe, wr]
      rfl
    have mirrorLength : mirrorSeed.length ≤ 7 := by simpa [mirrorSeed] using length
    have targetKnot := (Khovanov.Reduction.isKnot_markov move).mp mirrorKnot
    have targetUnit := (jonesCoefficient_markov move).symm.trans mirrorUnit
    exact (isUnknot_mirror_iff original).mp <| move.trans
      (detectShortPositiveWrithe mirrorSeed mirrorWrithe mirrorLength targetKnot targetUnit)

/-- A unit-Jones signed proper power of writhe one or minus one with a
nontrivial knot closure must have a normalized fifth-power seed with
at least nine crossings. -/
theorem exists_nine_crossing_normalized_seed_of_signedProperPower_counterexample
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (nontrivial : ¬ IsUnknot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (sign : let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
      wr = 1 ∨ wr = -1) :
    let original := addSignedFullTwists m (List.replicate n w).flatten
    let wr := writhe original
    ∃ seed : BraidWord 3, 9 ≤ seed.length ∧ writhe seed = 5*wr ∧
      MarkovEquivalent ⟨3,original⟩
        ⟨3,addSignedFullTwists (-2*wr) (List.replicate 5 seed).flatten⟩ := by
  let original := addSignedFullTwists m (List.replicate n w).flatten
  let wr := writhe original
  obtain ⟨seed,seedWrithe,move⟩ := exists_normalized_unitWrithe_signedProperPower
    w m n proper knot unit sign
  change wr = 1 ∨ wr = -1 at sign
  change writhe seed = 5*wr at seedWrithe
  change MarkovEquivalent ⟨3,original⟩
    ⟨3,addSignedFullTwists (-2*wr) (List.replicate 5 seed).flatten⟩ at move
  have targetKnot := (Khovanov.Reduction.isKnot_markov move).mp knot
  have targetUnit := (jonesCoefficient_markov move).symm.trans unit
  have long : 7 < seed.length := by
    apply Nat.lt_of_not_ge
    intro short
    apply nontrivial
    apply move.trans
    rcases sign with positive | negative
    · rw [positive] at seedWrithe targetKnot targetUnit ⊢
      exact signedFifthPower_isUnknot_of_shortSeed .positive seed seedWrithe short targetKnot targetUnit
    · rw [negative] at seedWrithe targetKnot targetUnit ⊢
      exact signedFifthPower_isUnknot_of_shortSeed .negative seed seedWrithe short targetKnot targetUnit
  have hw := writhe_eq_crossingCounts seed
  have hl := length_eq_crossingCounts seed
  exact ⟨seed, by rcases sign with h | h <;> rw [h] at seedWrithe <;> omega, seedWrithe, move⟩

end Jones.TL₄
