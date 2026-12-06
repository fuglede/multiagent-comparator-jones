import Proofs.EKTClaspFirstCutReduction
import Proofs.EKTClaspThreeTwists

/-!
Recover the three-projector profile at bracket parameter two from the
eight ordinary clasp evaluations with zero or one positive crossing
at each of the prescribed sites.
-/

namespace Jones.EKT

open SparseLaurent Lean.Grind

private def positiveIf (present : Bool) : List Sign :=
  if present then [.positive] else []

private def sampleScale (present : Bool) : Rat :=
  if present then 8 else 1

private def projectPair (turnback : Bool) (absent present : Rat) : Rat :=
  if turnback then present - 16*absent else -present - absent

private def projectPairInt (turnback : Bool) (absent present : Int) : Int :=
  if turnback then present - 16*absent else -present - absent

private theorem projectPairInt_cast (turnback : Bool) (absent present : Int) :
    (projectPairInt turnback absent present : Rat) = projectPair turnback (absent : Rat) (present : Rat) := by
  cases turnback <;> simp [projectPairInt,projectPair,Rat.intCast_sub,Rat.intCast_neg,Rat.intCast_mul]

private theorem projectPair_scale (turnback : Bool) (scale absent present : Rat) :
    projectPair turnback (scale*absent) (scale*present) = scale*projectPair turnback absent present := by
  cases turnback <;> simp only [projectPair,Bool.false_eq_true,ite_false,ite_true] <;> grind

private def sampleWeight (present : Bool) (channel : Bool → Rat) : Rat :=
  sampleScale present * twistChannelSum 2 (positiveIf present) channel

private theorem projectPair_sampleWeight (turnback : Bool) (channel : Bool → Rat) :
    projectPair turnback (sampleWeight false channel) (sampleWeight true channel) = -17 * channel turnback := by
  have throughEmpty : throughTwistWeight 2 [] = 1 := rfl
  have turnbackEmpty : turnbackTwistWeight 2 [] = 1 := rfl
  have throughPositive : throughTwistWeight 2 [.positive] = 2 := by decide +kernel
  have turnbackPositive : turnbackTwistWeight 2 [.positive] = (-1/8 : Rat) := by decide +kernel
  cases turnback <;> simp only [projectPair,sampleWeight,sampleScale,positiveIf,twistChannelSum,
    Bool.false_eq_true,ite_false,ite_true,throughEmpty,turnbackEmpty,throughPositive,turnbackPositive] <;> grind

private theorem projectPair_sampleWeight_commute (turnback present : Bool) (f g : Bool → Rat) :
    projectPair turnback (sampleWeight present f) (sampleWeight present g) =
      sampleWeight present (fun i => projectPair turnback (f i) (g i)) := by
  cases turnback <;> simp only [projectPair,sampleWeight,twistChannelSum,Bool.false_eq_true,ite_false,ite_true] <;> grind

private def projectSamples (values : Bool → Bool → Bool → Rat) (p q r : Bool) : Rat :=
  let slice (a b : Bool) := projectPair r (values a b false) (values a b true)
  let row (a : Bool) := projectPair q (slice a false) (slice a true)
  projectPair p (row false) (row true)

private def projectSamplesInt (values : Bool → Bool → Bool → Int) (p q r : Bool) : Int :=
  let slice (a b : Bool) := projectPairInt r (values a b false) (values a b true)
  let row (a : Bool) := projectPairInt q (slice a false) (slice a true)
  projectPairInt p (row false) (row true)

private theorem projectSamplesInt_cast (values : Bool → Bool → Bool → Int) (p q r : Bool) :
    (projectSamplesInt values p q r : Rat) = projectSamples (fun a b c => (values a b c : Rat)) p q r := by
  simp only [projectSamplesInt,projectSamples,projectPairInt_cast]

private theorem projectSamples_scale (values : Bool → Bool → Bool → Rat) (scale : Rat) (p q r : Bool) :
    projectSamples (fun a b c => scale * values a b c) p q r = scale * projectSamples values p q r := by
  simp only [projectSamples,projectPair_scale]

private theorem project_weightedCube (f : Bool → Bool → Bool → Rat) (p q r : Bool) :
    projectSamples (fun a b c => sampleWeight a
      (fun x => sampleWeight b (fun y => sampleWeight c (f x y)))) p q r =
        (-17 : Rat)^3 * f p q r := by
  simp only [projectSamples,projectPair_sampleWeight_commute,projectPair_sampleWeight]
  rw [show (-17 : Rat)^3 = -17 * (-17 * -17) by decide +kernel]
  grind

private def sampleEvaluation (clasp : TripleTwistClasp) (a b c : Bool) : Rat :=
  (sampleScale a * sampleScale b * sampleScale c) *
    claspEvaluation 2 (clasp.word (positiveIf a) (positiveIf b) (positiveIf c)) clasp.leftBox clasp.rightBox

private theorem sampleEvaluation_weighted (clasp : TripleTwistClasp) (a b c : Bool) :
    sampleEvaluation clasp a b c = sampleWeight a (fun p => sampleWeight b (fun q => sampleWeight c (fun r =>
      claspTripleProjector 2 clasp.front clasp.firstGap clasp.between clasp.secondGap clasp.following clasp.thirdGap
        clasp.tail clasp.leftBox clasp.rightBox p q r))) := by
  unfold sampleEvaluation TripleTwistClasp.word
  rw [claspEvaluation_threeTwists 2 (by decide +kernel)]
  simp only [sampleWeight,twistChannelSum]
  grind

private theorem project_evaluations (clasp : TripleTwistClasp) (p q r : Bool) :
    projectSamples (sampleEvaluation clasp) p q r =
      (-17 : Rat)^3 * claspTripleProjector 2 clasp.front clasp.firstGap clasp.between clasp.secondGap
        clasp.following clasp.thirdGap clasp.tail clasp.leftBox clasp.rightBox p q r := by
  simp only [show sampleEvaluation clasp = _ from funext (fun a => funext (fun b => funext
    (sampleEvaluation_weighted clasp a b))),project_weightedCube]

private def insertionSample (clasp : TripleTwistClasp) (a b c : Bool) : Int :=
  scaledSignedClaspAtTwo (clasp.word (positiveIf a) (positiveIf b) (positiveIf c))

abbrev ClaspPrefixSamples := ScaledClaspRow × ScaledClaspRow
abbrev ClaspSuffixSamples := (Array Int × Array Int) × (Array Int × Array Int)

private def suffixSample (samples : ClaspSuffixSamples) (b c : Bool) : Array Int :=
  let row := if b then samples.2 else samples.1
  if c then row.2 else row.1

/-- Cache the four scaled suffix vectors with zero or one positive
crossing at each of the last two sites. -/
def claspSiteTripleTailSamples (q r : ClaspSite) : ClaspSuffixSamples :=
  let tail := scaledClaspVector (claspWord.drop r.1.val)
  let rCrossing : Crossing 3 := ⟨r.2,.positive⟩
  let qCrossing : Crossing 3 := ⟨q.2,.positive⟩
  let between := claspSegment q.1 r.1
  let withoutLast := between.foldr scaledClaspStep tail
  let withLast := between.foldr scaledClaspStep (scaledClaspStep rCrossing tail)
  let withMiddle := scaledClaspStep qCrossing withoutLast
  let withBoth := scaledClaspStep qCrossing withLast
  ((withoutLast,withLast),(withMiddle,withBoth))

private theorem scaledClaspVector_cons (c : Crossing 3) (word : BraidWord 3) :
    scaledClaspStep c (scaledClaspVector word) = scaledClaspVector (c :: word) := rfl

private theorem scaledClaspVector_append (front tail : BraidWord 3) :
    front.foldr scaledClaspStep (scaledClaspVector tail) = scaledClaspVector (front ++ tail) := by
  simp only [scaledClaspVector,List.foldr_append]

/-- Cache the prefix rows with and without a positive crossing at the
first site. -/
def claspSiteTripleFrontSamples (p : ClaspSite) : ClaspPrefixSamples :=
  let front := scaledClaspPrefix (claspWord.take p.1.val)
  let crossed := scaledClaspAdvance front ⟨p.2,.positive⟩
  (front,crossed)

/-- Move the four suffix samples through the fixed segment from the first
cut to the second cut. All three choices of first gap share these samples. -/
def claspSiteTripleCarrySamples (p q : ClaspCut) (samples : ClaspSuffixSamples) : ClaspSuffixSamples :=
  let transfer := (claspSegment p q).foldr scaledClaspStep
  ((transfer samples.1.1,transfer samples.1.2),(transfer samples.2.1,transfer samples.2.2))

private def cachedInsertionSamples (front : ClaspPrefixSamples) (tail : ClaspSuffixSamples) :
    Bool → Bool → Bool → Int :=
  fun a b c => (if a then front.2 else front.1).evaluate (suffixSample tail b c)

private def insertionSamples (p q r : ClaspSite) : Bool → Bool → Bool → Int :=
  cachedInsertionSamples (claspSiteTripleFrontSamples p)
    (claspSiteTripleCarrySamples p.1 q.1 (claspSiteTripleTailSamples q r))

private theorem insertionSamples_eq (p q r : ClaspSite) (a b c : Bool) :
    insertionSamples p q r a b c = insertionSample (claspAtSites p q r) a b c := by
  cases a <;> cases b <;> cases c <;>
    simp only [insertionSamples,cachedInsertionSamples,claspSiteTripleFrontSamples,claspSiteTripleCarrySamples,suffixSample,
      insertionSample,claspSiteTripleTailSamples,scaledClaspVector_append,scaledClaspVector_cons,
      scaledClaspAdvance_evaluate,scaledClaspPrefix_evaluate,claspAtSites,TripleTwistClasp.word,positiveIf,twistBlock,
      Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,List.nil_append,List.cons_append]

private theorem insertion_length (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val)
    (qr : q.1.val ≤ r.1.val) (a b c : Bool) :
    ((claspAtSites p q r).word (positiveIf a) (positiveIf b) (positiveIf c)).length =
      8 + a.toNat + b.toNat + c.toNat := by
  have positiveLength (a : Bool) : (positiveIf a).length = a.toNat := by cases a <;> rfl
  have baseLength : claspWord.length = 8 := rfl
  simp only [claspAtSites,TripleTwistClasp.word,claspSegment,twistBlock,List.length_append,
    List.length_map,List.length_take,List.length_drop,positiveLength,baseLength]
  have pb := p.1.isLt
  have qb := q.1.isLt
  have rb := r.1.isLt
  omega

private theorem insertion_scale (a b c : Bool) :
    (2 : Rat)^36 * (8 : Rat)^(8 + a.toNat + b.toNat + c.toNat) =
      (2 : Rat)^60 * (sampleScale a * sampleScale b * sampleScale c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem insertionSample_cast (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val)
    (qr : q.1.val ≤ r.1.val) (a b c : Bool) :
    (insertionSample (claspAtSites p q r) a b c : Rat) = (2 : Rat)^60 * sampleEvaluation (claspAtSites p q r) a b c := by
  unfold insertionSample sampleEvaluation
  rw [scaledSignedClaspAtTwo_correct, insertion_length p q r pq qr, insertion_scale, Rat.mul_assoc]
  rfl

private theorem projectorNumerator_cast (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val)
    (qr : q.1.val ≤ r.1.val) (a b c : Bool) :
    (projectSamplesInt (insertionSamples p q r) a b c : Rat) =
      (2 : Rat)^60 * ((-17 : Rat)^3 * claspTripleProjector 2
        (claspWord.take p.1.val) p.2 (claspSegment p.1 q.1) q.2
        (claspSegment q.1 r.1) r.2 (claspWord.drop r.1.val)
        tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) a b c) := by
  have samples : (fun a b c => (insertionSamples p q r a b c : Rat)) =
      fun a b c => (2 : Rat)^60 * sampleEvaluation (claspAtSites p q r) a b c := by
    funext a b c
    rw [insertionSamples_eq, insertionSample_cast p q r pq qr]
  rw [projectSamplesInt_cast, samples, projectSamples_scale, project_evaluations]
  rfl

private def cacheSamples (sample : Bool → Bool → Bool → Int) : Array Int :=
  #[sample false false false,sample false false true,sample false true false,sample false true true,
    sample true false false,sample true false true,sample true true false,sample true true true]

private def cachedSample (samples : Array Int) (a b c : Bool) : Int :=
  samples[4*a.toNat + 2*b.toNat + c.toNat]!

private theorem cachedSample_eq (sample : Bool → Bool → Bool → Int) : cachedSample (cacheSamples sample) = sample := by
  funext a b c
  cases a <;> cases b <;> cases c <;> rfl

/-- The eight projector numerators, using a cached prefix pair
and the four suffix vectors carried back to the first cut. -/
def claspSiteTripleProfileKeyFromSamples (front : ClaspPrefixSamples)
    (tail : ClaspSuffixSamples) : List Int :=
  let samples := cacheSamples (cachedInsertionSamples front tail)
  let project := projectSamplesInt (cachedSample samples)
  [project false false false,project false false true,project false true false,project false true true,
    project true false false,project true false true,project true true false,project true true true]

/-- The numerators of the eight spectral coefficients, in Boolean order,
with common denominator 2^60 * (-17)^3. -/
def claspSiteTripleProfileKey (p q r : ClaspSite) : List Int :=
  claspSiteTripleProfileKeyFromSamples (claspSiteTripleFrontSamples p)
    (claspSiteTripleCarrySamples p.1 q.1 (claspSiteTripleTailSamples q r))

def decodeClaspSiteTripleProfile (key : List Int) : RationalTrilinear.Coefficients :=
  let coeff (i : Nat) : Rat := (key[i]! : Rat) / ((2 : Rat)^60 * (-17 : Rat)^3)
  ⟨⟨coeff 0,coeff 2,coeff 1,coeff 3⟩,⟨coeff 4,coeff 6,coeff 5,coeff 7⟩⟩

private theorem projectorNumerator_decode (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val)
    (qr : q.1.val ≤ r.1.val) (a b c : Bool) :
    (projectSamplesInt (insertionSamples p q r) a b c : Rat) / ((2 : Rat)^60 * (-17 : Rat)^3) =
      claspTripleProjector 2 (claspWord.take p.1.val) p.2 (claspSegment p.1 q.1) q.2
        (claspSegment q.1 r.1) r.2 (claspWord.drop r.1.val)
        tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) a b c := by
  rw [projectorNumerator_cast p q r pq qr,← Rat.mul_assoc,Rat.div_def]
  have cancel := Rat.mul_inv_cancel ((2 : Rat)^60 * (-17 : Rat)^3) (by decide +kernel)
  grind

/-- The computed integer key determines the exact rational profile. -/
theorem decodeClaspSiteTripleProfile_correct (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val)
    (qr : q.1.val ≤ r.1.val) :
    decodeClaspSiteTripleProfile (claspSiteTripleProfileKey p q r) =
      claspTripleTwistProfile (claspWord.take p.1.val) p.2 (claspSegment p.1 q.1) q.2
        (claspSegment q.1 r.1) r.2 (claspWord.drop r.1.val) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) := by
  have coefficients (a b c : Bool) := projectorNumerator_decode p q r pq qr a b c
  simp only [insertionSamples] at coefficients
  simp only [decodeClaspSiteTripleProfile,claspSiteTripleProfileKey,claspSiteTripleProfileKeyFromSamples,
    cachedSample_eq,claspTripleTwistProfile,List.getElem!_cons_zero,List.getElem!_cons_succ,coefficients]

/-- A passing dyadic interval test excludes all net twist lengths and all
writhe normalizations for these three ordered sites. -/
theorem claspSiteTripleProfile_nonunit (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (fuel : Nat)
    (checked : checkTripleTwistProfile (decodeClaspSiteTripleProfile (claspSiteTripleProfileKey p q r)) fuel = true)
    (left middle right : List Sign) (writhe : Int) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  rw [decodeClaspSiteTripleProfile_correct p q r pq qr] at checked
  exact clasp_threeTwists_nonunit_of_profile (claspWord.take p.1.val) p.2 left (claspSegment p.1 q.1) q.2 middle
    (claspSegment q.1 r.1) r.2 right (claspWord.drop r.1.val) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
    fuel checked writhe

/-- Integer coefficients of the spectral terms evaluated at two, with
common scale 2^66. The target term is the evaluated cube of the loop value. -/
def claspSiteSpectralInteger (key : List Int) : ClaspSpectralTerm → Int
  | none => (2 : Int)^60 * (-17 : Int)^3
  | some (a,b,c) => key[4*a.toNat + 2*b.toNat + c.toNat]!

theorem claspSiteSpectralInteger_cast (p q r : ClaspSite) (pq : p.1.val ≤ q.1.val)
    (qr : q.1.val ≤ r.1.val) (term : ClaspSpectralTerm) :
    (claspSiteSpectralInteger (claspSiteTripleProfileKey p q r) term : Rat) =
      (2 : Rat)^66 * evaluate 2 ((claspAtSites p q r).numerator term) := by
  cases term with
  | none =>
    change (((2 : Int)^60 * (-17 : Int)^3 : Int) : Rat) = (2 : Rat)^66 * evaluate 2 (loopPolynomial 3)
    decide +kernel
  | some channel =>
    obtain ⟨a,b,c⟩ := channel
    have lookup :
        claspSiteSpectralInteger (claspSiteTripleProfileKey p q r) (some (a,b,c)) =
          projectSamplesInt (insertionSamples p q r) a b c := by
      cases a <;> cases b <;> cases c <;>
        simp only [claspSiteSpectralInteger,claspSiteTripleProfileKey,claspSiteTripleProfileKeyFromSamples,
          cachedSample_eq,insertionSamples] <;> rfl
    rw [lookup,projectorNumerator_cast p q r pq qr]
    simp only [TripleTwistClasp.numerator,claspAtSites,evaluate_claspTripleLaurent
      2 (by decide : (2 : Rat) ≠ 0) (by decide +kernel : TwoPassTrace.loopValue 2 ≠ 0)]
    simp only [← Rat.mul_assoc]
    rw [show (2 : Rat)^60 * (-17 : Rat)^3 = (2 : Rat)^66 * TwoPassTrace.loopValue 2^3 by decide +kernel]

end Jones.EKT
