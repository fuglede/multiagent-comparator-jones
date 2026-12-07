import Proofs.FourStrandTwistedPowerResidues
import Proofs.BraidMarkovReplay
import Proofs.ThreeStrandDetection
import Proofs.FourStrandSignedTwists
import Proofs.FourStrandUnitConstraints

/-!
A short positive seed meets the exact trace pattern suggested by the
normalized exponent-five congruences. A checked Markov replay identifies
its signed full-twist fifth power as the unknot.
-/

namespace Jones.TL₄

/-- The positive seed `(sigma_1 sigma_2)^2 sigma_3`. -/
def fifthPowerExampleSeed : BraidWord 3 :=
  [⟨0,.positive⟩,⟨1,.positive⟩,⟨0,.positive⟩,⟨1,.positive⟩,⟨2,.positive⟩]

/-- The example seed has standard trace `-t^2` and folded trace
`t^3-t^2`. -/
theorem fifthPowerExampleSeed_traces :
    standardTracePolynomial fifthPowerExampleSeed = [(2,-1)] ∧
    foldedTracePolynomial fifthPowerExampleSeed = [(2,-1),(3,1)] := by
  decide +kernel

private def exampleEdits : List BraidMarkovReplay.Edit :=
  [.fixed 3 [.cycle 23, .cancel 0 0, .cycle 24],
  .fixed 3 [.cycle 22, .cancel 0 0, .cycle 23],
  .fixed 3 [.cycle 44, .cancel 0 0, .cycle 2],
  .fixed 3 [.cycle 40, .cancel 0 0, .cycle 1],
  .fixed 3 [.cycle 39, .cancel 0 0],
  .fixed 3 [.cycle 17, .exposeCycle 1, .cycle 38, .cycle 37],
  .fixed 3 [.cycle 3, .cancel 0 0, .cycle 34],
  .fixed 3 [.braid 0 0 0, .cycle 22],
  .fixed 3 [.cycle 17, .cancel 0 0, .cycle 18],
  .fixed 3 [.cycle 16, .cancel 0 0, .cycle 17],
  .fixed 3 [.cycle 13, .braid 0 0 0, .cycle 20],
  .fixed 3 [.cycle 15, .cancel 0 0, .cycle 16],
  .fixed 3 [.cycle 14, .cancel 0 0, .cycle 15],
  .fixed 3 [.cycle 13, .cancel 0 0, .cycle 14],
  .fixed 3 [.cycle 2, .exposeCycle 1, .cycle 26, .cycle 25],
  .fixed 3 [.braid 0 0 0, .cycle 6],
  .fixed 3 [.cycle 20, .cancel 0 0, .cycle 5],
  .fixed 3 [.cycle 18, .exposeCycle 1, .cycle 24, .cycle 7],
  .fixed 3 [.cycle 19, .cancel 0 0, .cycle 4],
  .fixed 3 [.cycle 16, .braid 0 0 0, .cycle 7],
  .fixed 3 [.cycle 18, .cancel 0 0, .cycle 3],
  .fixed 3 [.cycle 17, .cancel 0 0, .cycle 2],
  .fixed 3 [.cycle 16, .cancel 0 0, .cycle 1],
  .fixed 3 [.cycle 6, .braid 0 0 0, .cycle 11],
  .fixed 3 [.cycle 8, .braid 0 0 0, .cycle 9],
  .fixed 3 [.cycle 10, .cancel 0 0, .cycle 5],
  .fixed 3 [.cycle 2, .exposeCycle 1, .cycle 14, .cycle 13],
  .fixed 3 [.cycle 3, .braid 0 0 0, .cycle 12],
  .fixed 3 [.cycle 5, .cancel 0 0, .cycle 8],
  .fixed 3 [.cycle 4, .exposeCycle 1, .cycle 12, .cycle 9],
  .fixed 3 [.cycle 5, .cancel 0 0, .cycle 6],
  .fixed 3 [.cycle 1, .braid 0 0 0, .cycle 10],
  .fixed 3 [.cycle 3, .cancel 0 0, .cycle 6],
  .fixed 3 [.cycle 2, .cancel 0 0, .cycle 5],
  .fixed 3 [.cycle 4, .braid 0 0 0, .cycle 3],
  .trim 5 true,
  .fixed 2 [.cycle 1],
  .fixed 2 [.cycle 4, .cancel 0 0],
  .fixed 2 [.cycle 3, .cancel 0 0],
  .trim 1 true,
  .trim 0 true]

/-- The fifth power of the displayed seed with two negative full twists
has unknot closure. -/
theorem fifthPowerExample_isUnknot :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 fifthPowerExampleSeed).flatten⟩ := by
  apply BraidMarkovReplay.checkUnknot_sound (edits := exampleEdits)
  decide +kernel

section UniformSeeds

open ArtinWord (Cyclic ofWord ofWord_eq_iff generator generator_commute generator_braid mul_assoc)

private def positiveWord (indices : List (Fin 3)) : BraidWord 3 :=
  indices.map fun i => ⟨i,.positive⟩

private def exampleIndices : List (Fin 3) := [0,1,0,1,2]

private abbrev SeedReached :=
  {indices : List (Fin 3) // Cyclic (ofWord fifthPowerExampleSeed) (ofWord (positiveWord indices))}

private def rotateIndices (k : Nat) (w : List (Fin 3)) : List (Fin 3) :=
  w.drop k ++ w.take k

private theorem rotateIndices_cyclic (k : Nat) (w : List (Fin 3)) :
    Cyclic (ofWord (positiveWord w)) (ofWord (positiveWord (rotateIndices k w))) := by
  have move := Cyclic.cycle (ofWord (positiveWord (w.take k))) (ofWord (positiveWord (w.drop k)))
  rw [← ArtinWord.ofWord_append, ← ArtinWord.ofWord_append] at move
  simpa only [positiveWord, ← List.map_append, List.take_append_drop, rotateIndices] using move

private def commuteHead : (w : List (Fin 3)) →
    Option {v : List (Fin 3) // ofWord (positiveWord w) = ofWord (positiveWord v)}
  | i::j::w =>
    if h : i.val+1 < j.val ∨ j.val+1 < i.val then
      some ⟨j::i::w, by
        have pair : generator i .positive*generator j .positive =
            generator j .positive*generator i .positive := by
          rcases h with left | right
          · exact generator_commute i j left
          · exact (generator_commute j i right).symm
        simpa only [positiveWord, List.map_cons, ArtinWord.ofWord_cons, mul_assoc]
          using congrArg (fun x => x*ofWord (positiveWord w)) pair⟩
    else none
  | _ => none

private def braidHead : (w : List (Fin 3)) →
    Option {v : List (Fin 3) // ofWord (positiveWord w) = ofWord (positiveWord v)}
  | i::j::k::w =>
    if h : k = i ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) then
      some ⟨j::i::j::w, by
        obtain ⟨same,adjacent⟩ := h
        subst k
        have triple : generator i .positive*generator j .positive*generator i .positive =
            generator j .positive*generator i .positive*generator j .positive := by
          rcases adjacent with left | right
          · exact generator_braid i j left
          · exact (generator_braid j i right).symm
        simpa only [positiveWord, List.map_cons, ArtinWord.ofWord_cons, mul_assoc]
          using congrArg (fun x => x*ofWord (positiveWord w)) triple⟩
    else none
  | _ => none

private def reachSeed (prior : SeedReached) (cut action : Nat) : Option SeedReached := do
  let rotated := rotateIndices cut prior.val
  let move := prior.property.trans (rotateIndices_cyclic cut prior.val)
  match action with
  | 0 => some ⟨rotated,move⟩
  | k+1 => do
    let ⟨w,eq⟩ ← if k = 0 then commuteHead rotated else braidHead rotated
    return ⟨w,eq ▸ move⟩

private def exampleClassSteps : List (Nat × Nat × Nat) :=
  [
  (0,0,2), (0,1,0), (0,1,2), (0,2,0), (0,3,0), (0,4,0), (0,4,1),
  (1,1,0), (1,2,0), (1,3,0), (1,3,2), (1,4,0), (3,1,0), (3,2,0),
  (3,2,1), (3,3,0), (3,3,1), (3,4,0), (7,1,0), (7,2,0), (7,2,2),
  (7,3,0), (7,3,2), (7,4,0), (11,1,0), (11,2,0), (11,2,1), (11,3,0),
  (11,4,0), (11,4,2), (15,1,0), (15,2,0), (15,3,0), (15,4,0), (17,1,0),
  (17,1,1), (17,3,0), (17,4,0), (23,1,0), (23,2,0), (23,2,2), (23,3,0),
  (23,4,0), (27,2,0), (27,2,2), (27,3,0), (27,4,0), (30,1,0), (30,2,0),
  (30,3,0), (30,3,1), (30,4,0), (30,4,1), (36,1,0), (36,2,0), (36,3,0),
  (36,4,0), (45,1,0), (45,2,0), (45,2,1), (45,4,0), (53,1,0), (53,2,0),
  (53,3,0), (53,4,0), (60,1,0), (60,2,0), (60,3,0), (60,4,0)
  ]

private def exampleClass : Array SeedReached :=
  exampleClassSteps.foldl
    (fun table (parent,cut,action) =>
      match (table[parent]?).bind (fun earlier => reachSeed earlier cut action) with
      | none => table
      | some found => table.push found)
    #[⟨exampleIndices,.refl _⟩]

private def inExampleClass (w : List (Fin 3)) : Bool :=
  exampleClass.toList.any (fun entry => entry.val == w)

private def fifthTraceFromSeed (trace : Int) : Int := trace^5-5*trace^3+5*trace

private theorem foldedTrace_fifth_from_seed (w : BraidWord 3) :
    foldedTraceAtMinusOneInt (List.replicate 5 w).flatten =
      fifthTraceFromSeed (foldedTraceAtMinusOneInt w) := by
  let T (k : Nat) := foldedTraceAtMinusOneInt (List.replicate (k+1) w).flatten
  have recur := foldedTraceAtMinusOneInt_replicate_second_order w
  change T 1 = T 0^2-2 ∧ ∀ k, T (k+2) = T 0*T (k+1)-T k at recur
  have t2 : T 2 = T 0*T 1-T 0 := recur.2 0
  have t3 : T 3 = T 0*T 2-T 1 := recur.2 1
  have t4 : T 4 = T 0*T 3-T 2 := recur.2 2
  have t0 : T 0 = foldedTraceAtMinusOneInt w := by
    simp [T, List.replicate_succ, List.flatten_cons]
  change T 4 = fifthTraceFromSeed _
  rw [t4,t3,t2,recur.1, t0]
  unfold fifthTraceFromSeed
  grind only

private theorem positiveFive_unit_trace_residue (a b c d e : Fin 3)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 (positiveWord [a,b,c,d,e])).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2)
      (List.replicate 5 (positiveWord [a,b,c,d,e])).flatten⟩ = oneCoefficient) :
    fifthTraceFromSeed (foldedTraceAtMinusOneInt (positiveWord [a,b,c,d,e])) % 5 = 3 := by
  let w := positiveWord [a,b,c,d,e]
  let power := (List.replicate 5 w).flatten
  have constraint := unitJones_signedFullTwist_power_congruence w (-2) 5 (by decide) knot unit
  have wr : writhe power = 25 := rfl
  change (5 : Int) ∣ (if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1)-
    2*(-2)*(2-foldedTraceAtMinusOneInt power) at constraint
  rw [wr] at constraint
  rw [show (if (-((25+1)/2) : Int) % 2 = 0 then (1 : Int) else -1) = -1 by decide,
    show (2 : Int)*(-2) = -4 by decide] at constraint
  have trace := foldedTrace_fifth_from_seed w
  change foldedTraceAtMinusOneInt power = _ at trace
  rw [trace] at constraint
  change fifthTraceFromSeed (foldedTraceAtMinusOneInt w) % 5 = 3
  omega

private theorem positiveFive_class_check : ∀ a b c d e : Fin 3,
    ClosurePermutation.cycleCount (List.replicate 5 [a,b,c,d,e]).flatten = 1 →
    fifthTraceFromSeed (foldedTraceAtMinusOneInt (positiveWord [a,b,c,d,e])) % 5 = 3 →
    inExampleClass [a,b,c,d,e] = true := by
  decide +kernel

/-- A unit-Jones knot obtained by two negative full twists of the
fifth power of a positive five-crossing four-strand seed is the unknot. -/
theorem signedFifthPower_isUnknot_of_positiveFiveSeed
    (a b c d e : Fin 3)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 (positiveWord [a,b,c,d,e])).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2)
      (List.replicate 5 (positiveWord [a,b,c,d,e])).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 (positiveWord [a,b,c,d,e])).flatten⟩ := by
  let w := positiveWord [a,b,c,d,e]
  have untwisted := (addSignedFullTwists_isKnot_iff (-2) (List.replicate 5 w).flatten).mp knot
  have cycles : ClosurePermutation.cycleCount (List.replicate 5 [a,b,c,d,e]).flatten = 1 := by
    change componentCount (((List.replicate 5 w).flatten).map
      (fun c => (c.index, Routing.crossed))) = 1 at untwisted
    rw [ClosurePermutation.componentCount_eq_cycleCount] at untwisted
    exact untwisted
  have contains := positiveFive_class_check a b c d e cycles
    (positiveFive_unit_trace_residue a b c d e knot unit)
  obtain ⟨member,_,equal⟩ := List.any_eq_true.mp contains
  have same : member.val = [a,b,c,d,e] := beq_iff_eq.mp equal
  have move := member.property
  rw [same] at move
  exact (signedFullTwist_power_markov_of_cyclic move.symm (-2) 5).trans fifthPowerExample_isUnknot

private theorem signedFifthPower_isUnknot_of_negativeFiveSeed
    (a b c d e : Fin 3)
    (knot : IsKnot ⟨3,addSignedFullTwists 2
      (List.replicate 5 ((positiveWord [a,b,c,d,e]).map Crossing.mirror)).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2
      (List.replicate 5 ((positiveWord [a,b,c,d,e]).map Crossing.mirror)).flatten⟩ =
        oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2
      (List.replicate 5 ((positiveWord [a,b,c,d,e]).map Crossing.mirror)).flatten⟩ := by
  let w := positiveWord [a,b,c,d,e]
  let negative := (List.replicate 5 (w.map Crossing.mirror)).flatten
  let source : Braid := ⟨3,addSignedFullTwists 2 negative⟩
  let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩
  have powerMirror : negative.map Crossing.mirror = (List.replicate 5 w).flatten := by
    simp [negative, List.map_map, Function.comp_def]
  have move : MarkovEquivalent source.mirror target := by
    have replay := (mirror_doubleFullTwist negative).markov
    rw [powerMirror] at replay
    exact replay
  have mirrorKnot : IsKnot source.mirror := by
    change IsKnot source at knot
    simpa [IsKnot, Braid.mirror, List.map_map, Function.comp_def, Crossing.mirror] using knot
  have mirrorUnit : jonesCoefficient source.mirror = oneCoefficient := by
    change jonesCoefficient source = oneCoefficient at unit
    funext j
    change jonesCoefficient ⟨3, source.word.map (fun x => ⟨x.index,x.sign.flip⟩)⟩ j =
      oneCoefficient j
    rw [ThreeStrand.jonesCoefficient_mirror, show (⟨3,source.word⟩ : Braid) = source from rfl, unit]
    simp [oneCoefficient]
  have targetKnot := (Khovanov.Reduction.isKnot_markov move).mp mirrorKnot
  have targetUnit := (jonesCoefficient_markov move).symm.trans mirrorUnit
  have targetUnknot := signedFifthPower_isUnknot_of_positiveFiveSeed
    a b c d e targetKnot targetUnit
  exact (isUnknot_mirror_iff source).mp (move.trans targetUnknot)

/-- A fifth power of a uniform-sign five-crossing seed, with two outer
full twists of the opposite sign, has unknot closure if its Jones
polynomial is one and its closure has one component. -/
theorem signedFifthPower_isUnknot_of_uniformFiveSeed
    (s : Sign) (a b c d e : Fin 3) :
    let seed : BraidWord 3 := [⟨a,s⟩,⟨b,s⟩,⟨c,s⟩,⟨d,s⟩,⟨e,s⟩]
    let closure : Braid :=
      ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 seed).flatten⟩
    IsKnot closure → jonesCoefficient closure = oneCoefficient → IsUnknot closure := by
  cases s
  · exact signedFifthPower_isUnknot_of_positiveFiveSeed a b c d e
  · exact signedFifthPower_isUnknot_of_negativeFiveSeed a b c d e

private theorem uniform_seed_writhe (s : Sign) (w : BraidWord 3)
    (uniform : ∀ c ∈ w, c.sign = s) :
    writhe w = (w.length : Int)*s.exponent := by
  induction w with
  | nil => simp [writhe]
  | cons c w ih =>
    have head : c.sign = s := uniform c (by simp)
    have tail := ih (fun x mem => uniform x (List.mem_cons_of_mem _ mem))
    change c.sign.exponent+writhe w = ((w.length+1 : Nat) : Int)*s.exponent
    rw [head,tail,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

private theorem uniform_seed_indices (s : Sign) (w : BraidWord 3)
    (uniform : ∀ c ∈ w, c.sign = s) :
    (w.map Crossing.index).map (fun i => (⟨i,s⟩ : Crossing 3)) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have head : c.sign = s := uniform c (by simp)
    have tail := ih (fun x mem => uniform x (List.mem_cons_of_mem _ mem))
    cases c with
    | mk index sign =>
      change sign = s at head
      subst sign
      simp only [List.map_cons,tail]

private theorem indices_length_five (w : List (Fin 3)) (len : w.length = 5) :
    ∃ a b c d e : Fin 3, w = [a,b,c,d,e] := by
  rcases w with (_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,tail⟩⟩⟩⟩⟩⟩)
  all_goals simp only [List.length_nil,List.length_cons] at len
  all_goals try omega
  exact ⟨a,b,c,d,e,rfl⟩

/-- The normalized unit-writhe family is detected whenever the new
seed has uniform sign. -/
theorem signedFifthPower_isUnknot_of_uniformSeed
    (s : Sign) (seed : BraidWord 3) (wr : writhe seed = 5*s.exponent)
    (uniform : ∀ c ∈ seed, c.sign = s) :
    let closure : Braid :=
      ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 seed).flatten⟩
    IsKnot closure → jonesCoefficient closure = oneCoefficient → IsUnknot closure := by
  have formula := uniform_seed_writhe s seed uniform
  have length : seed.length = 5 := by
    cases s <;> simp only [Sign.exponent] at formula wr <;> omega
  have indexLength : (seed.map Crossing.index).length = 5 := by
    simpa only [List.length_map] using length
  obtain ⟨a,b,c,d,e,equal⟩ := indices_length_five _ indexLength
  have shape := (uniform_seed_indices s seed uniform).symm
  rw [equal] at shape
  rw [shape]
  exact signedFifthPower_isUnknot_of_uniformFiveSeed s a b c d e

/-- A counterexample in the signed proper-power family at writhe
one or minus one must have a normalized fifth-power seed with at least
seven crossings. -/
theorem exists_long_normalized_seed_of_signedProperPower_counterexample
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (nontrivial : ¬ IsUnknot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (mixed : let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
      wr = 1 ∨ wr = -1) :
    let original := addSignedFullTwists m (List.replicate n w).flatten
    let wr := writhe original
    ∃ seed : BraidWord 3, 7 ≤ seed.length ∧ writhe seed = 5*wr ∧
      MarkovEquivalent ⟨3,original⟩
        ⟨3,addSignedFullTwists (-2*wr) (List.replicate 5 seed).flatten⟩ := by
  let original := addSignedFullTwists m (List.replicate n w).flatten
  let wr := writhe original
  obtain ⟨seed,seedWrithe,move⟩ := exists_normalized_unitWrithe_signedProperPower
    w m n proper knot unit mixed
  let target : Braid := ⟨3,addSignedFullTwists (-2*wr) (List.replicate 5 seed).flatten⟩
  change writhe seed = 5*wr at seedWrithe
  change MarkovEquivalent ⟨3,original⟩ target at move
  change wr = 1 ∨ wr = -1 at mixed
  have targetKnot := (Khovanov.Reduction.isKnot_markov move).mp knot
  have targetUnit := (jonesCoefficient_markov move).symm.trans unit
  have noTarget : ¬ IsUnknot target := fun h => nontrivial (move.trans h)
  have length := length_eq_crossingCounts seed
  have countWrithe := writhe_eq_crossingCounts seed
  have negative : 0 < negativeCrossingCount seed := by
    by_cases h : 0 < negativeCrossingCount seed
    · exact h
    have zero : negativeCrossingCount seed = 0 := by omega
    have sign : wr = 1 := by omega
    have all (c : Crossing 3) (mem : c ∈ seed) : c.sign = .positive := by
      have avoid := List.countP_eq_zero.mp zero c mem
      cases hc : c.sign <;> simp [hc] at avoid ⊢
    have unknot := signedFifthPower_isUnknot_of_uniformSeed .positive seed
      (by rw [seedWrithe, sign]; rfl) all
      (by simpa [target,sign,Sign.exponent] using targetKnot)
      (by simpa [target,sign,Sign.exponent] using targetUnit)
    exact (noTarget (by simpa [target,sign,Sign.exponent] using unknot)).elim
  have positive : 0 < positiveCrossingCount seed := by
    by_cases h : 0 < positiveCrossingCount seed
    · exact h
    have zero : positiveCrossingCount seed = 0 := by omega
    have sign : wr = -1 := by omega
    have all (c : Crossing 3) (mem : c ∈ seed) : c.sign = .negative := by
      have avoid := List.countP_eq_zero.mp zero c mem
      cases hc : c.sign <;> simp [hc] at avoid ⊢
    have unknot := signedFifthPower_isUnknot_of_uniformSeed .negative seed
      (by rw [seedWrithe, sign]; rfl) all
      (by simpa [target,sign,Sign.exponent] using targetKnot)
      (by simpa [target,sign,Sign.exponent] using targetUnit)
    exact (noTarget (by simpa [target,sign,Sign.exponent] using unknot)).elim
  exact ⟨seed,by omega,seedWrithe,move⟩

end UniformSeeds

end Jones.TL₄
