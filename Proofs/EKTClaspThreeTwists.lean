import Proofs.EKTClaspTwoSites

/-!
# Dyadic interval test for three twist blocks

The three spectral channels give a trilinear profile. After taking
out the dominant signed power of two from each twist block, their
ratios range over three discrete dyadic sets. A checked subdivision
bounds the residual profile between consecutive signed powers of two.
-/

namespace Jones.EKT

open SparseLaurent Lean.Grind

private abbrev TripleProfile := RationalTrilinear.Coefficients

private def weightedTriple (p : TripleProfile) (left middle right : Rat × Rat) : Rat :=
  left.1*weightedProfile p.constant middle.1 middle.2 right.1 right.2 +
    left.2*weightedProfile p.slope middle.1 middle.2 right.1 right.2

private def channelWeights (signs : List Sign) : Rat × Rat :=
  (throughTwistWeight 2 signs, turnbackTwistWeight 2 signs)

/-- The eight channel coefficients of three prescribed gaps at parameter two. -/
def claspTripleTwistProfile (front : BraidWord 3) (i : Fin 3) (between : BraidWord 3) (j : Fin 3)
    (following : BraidWord 3) (k : Fin 3) (tail : BraidWord 3) (x y : BracketVector) : TripleProfile :=
  let c := claspTripleProjector 2 front i between j following k tail x y
  ⟨⟨c false false false, c false true false, c false false true, c false true true⟩,
   ⟨c true false false, c true true false, c true false true, c true true true⟩⟩

private theorem claspTripleTwistProfile_correct (front : BraidWord 3) (i : Fin 3) (left : List Sign)
    (between : BraidWord 3) (j : Fin 3) (middle : List Sign) (following : BraidWord 3) (k : Fin 3)
    (right : List Sign) (tail : BraidWord 3) (x y : BracketVector) :
    claspEvaluation 2 (front ++ (twistBlock i left ++ (between ++
      (twistBlock j middle ++ (following ++ (twistBlock k right ++ tail)))))) x y =
      weightedTriple (claspTripleTwistProfile front i between j following k tail x y)
        (channelWeights left) (channelWeights middle) (channelWeights right) := by
  rw [claspEvaluation_threeTwists 2 (by decide +kernel)]
  simp only [claspTripleTwistProfile, weightedTriple, weightedProfile, channelWeights, twistChannelSum]
  grind

private def orientTriple (p : TripleProfile) (l m r : TwistDirection) : TripleProfile :=
  let through := orientTwistProfile p.constant m r
  let turnback := orientTwistProfile p.slope m r
  match l with
  | .negative => ⟨turnback,through⟩
  | _ => ⟨through,turnback⟩

private def normalizedChannels (d : TwistDirection) (s x : Rat) : Rat × Rat :=
  (s*d.throughRatio x, s*d.turnbackRatio x)

private theorem weightedTriple_factor (p : TripleProfile) (l m r : TwistDirection) (u v w a b c : Rat) :
    weightedTriple p (normalizedChannels l u a) (normalizedChannels m v b) (normalizedChannels r w c) =
      u*v*w*(orientTriple p l m r).value a b c := by
  simp only [weightedTriple, normalizedChannels, weightedProfile_factor]
  cases l <;> simp only [TwistDirection.throughRatio, TwistDirection.turnbackRatio,
    orientTriple, RationalTrilinear.Coefficients.value] <;> grind

/-- Check all sign directions and zero exponents of a three-gap profile. -/
def checkTripleTwistProfile (p : TripleProfile) (fuel : Nat) : Bool :=
  TwistDirection.all.all fun l => TwistDirection.all.all fun m => TwistDirection.all.all fun r =>
    TwistRatioRange.checkTriple (orientTriple p l m r) fuel l.ratioRange m.ratioRange r.ratioRange

private theorem tripleProfile_excludes_unit (p : TripleProfile) (fuel : Nat) (checked : checkTripleTwistProfile p fuel = true)
    (left middle right : List Sign) (n : Int) (s : Rat) (sign : s = 1 ∨ s = -1) :
    s*(2 : Rat)^n*weightedTriple p (channelWeights left) (channelWeights middle) (channelWeights right) ≠ 1 := by
  obtain ⟨l,u,g,a,hg,ha,lu,lv⟩ := twist_factor left
  obtain ⟨m,v,h,b,hh,hb,mu,mv⟩ := twist_factor middle
  obtain ⟨r,w,j,c,hj,hc,ru,rv⟩ := twist_factor right
  have hl := List.all_eq_true.mp checked l l.mem_all
  have hm := List.all_eq_true.mp hl m m.mem_all
  have hr := List.all_eq_true.mp hm r r.mem_all
  obtain ⟨e,inside⟩ := TwistRatioRange.checkTriple_sound (orientTriple p l m r) fuel l.ratioRange m.ratioRange r.ratioRange
    a b c ha hb hc hr
  have combined : s*g*h*j = 1 ∨ s*g*h*j = -1 := by
    rcases sign with hs | hs <;> rcases hg with h₁ | h₁ <;> rcases hh with h₂ | h₂ <;>
      rcases hj with h₃ | h₃ <;> rw [hs,h₁,h₂,h₃] <;> decide +kernel
  simp only [channelWeights, lu, lv, mu, mv, ru, rv]
  change s*(2 : Rat)^n*weightedTriple p (normalizedChannels l (g*(2 : Rat)^u) a)
    (normalizedChannels m (h*(2 : Rat)^v) b) (normalizedChannels r (j*(2 : Rat)^w) c) ≠ 1
  rw [weightedTriple_factor]
  have scaled := octave_not_unit_scaled ((orientTriple p l m r).value a b c) e (n+u+v+w) (s*g*h*j) combined inside
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
    Rat.zpow_add (by decide : (2 : Rat) ≠ 0)] at scaled
  grind

/-- A checked three-gap profile excludes unit Jones under any writhe normalization. -/
theorem clasp_threeTwists_nonunit_of_profile (front : BraidWord 3) (i : Fin 3) (left : List Sign)
    (between : BraidWord 3) (j : Fin 3) (middle : List Sign) (following : BraidWord 3) (k : Fin 3)
    (right : List Sign) (tail : BraidWord 3) (x y : BracketVector) (fuel : Nat)
    (checked : checkTripleTwistProfile (claspTripleTwistProfile front i between j following k tail x y) fuel = true)
    (writhe : Int) :
    coefficient (addShift [] (claspBracketFor (front ++ (twistBlock i left ++ (between ++
      (twistBlock j middle ++ (following ++ (twistBlock k right ++ tail)))))) x y)
      (-3*writhe) (Khovanov.paritySign writhe)) ≠ oneCoefficient := by
  intro unit
  have ha : (2 : Rat) ≠ 0 := by decide
  have h := evaluate_congr 2 (q := [(0,1)]) (fun e => by rw [congrFun unit e]; simp [coefficient, oneCoefficient])
  rw [evaluate_addShift _ ha, ← claspEvaluation_correct _ ha, claspTripleTwistProfile_correct] at h
  simp only [show evaluate 2 [] = 0 from rfl, Rat.zero_add,
    show evaluate 2 [(0,1)] = 1 by decide +kernel, Rat.mul_assoc] at h
  have sign : (Khovanov.paritySign writhe : Rat) = 1 ∨ (Khovanov.paritySign writhe : Rat) = -1 := by
    unfold Khovanov.paritySign
    split <;> simp
  exact tripleProfile_excludes_unit _ fuel checked left middle right (-3*writhe)
    (Khovanov.paritySign writhe) sign (by simpa only [Rat.mul_assoc] using h)

private def sampleProfile : TripleProfile :=
  let c (n : Int) : Rat := (n : Rat) / ((-17 : Rat)^3 * (2 : Rat)^60)
  ⟨⟨c (-77486652405055777920307269992448), c 67905876342687213514043022114816,
    c 72675809840717267688448157810688, c (-67886006490954448585823971442688)⟩,
   ⟨c 72675809840717267688448157810688, c (-67886006490954448585823971442688),
    c (-67886001637473120460041363652608), c 67887171024389335907624355364864⟩⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem sample_clasp_profile :
    claspTripleTwistProfile (claspWord.take 1) 2 ((claspWord.drop 1).take 1) 1
      ((claspWord.drop 2).take 1) 0 (claspWord.drop 3) tangleFiveOneTwo
      (mirrorBracket tangleFiveOneTwo) = sampleProfile := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem sample_boxes : checkTripleTwistProfile sampleProfile 12 = true := by decide +kernel

/-- Arbitrary twist blocks at cuts one, two, and three and gaps two,
one, and zero respectively have nonunit Jones. Cuts and gaps start at zero. -/
theorem clasp_twists_cuts_one_two_three_nonunit (left middle right : List Sign) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor (claspWord.take 1 ++ (twistBlock 2 left ++
      ((claspWord.drop 1).take 1 ++ (twistBlock 1 middle ++
        ((claspWord.drop 2).take 1 ++ (twistBlock 0 right ++ claspWord.drop 3))))))
      tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) (-3*writhe) (Khovanov.paritySign writhe)) ≠ oneCoefficient := by
  apply clasp_threeTwists_nonunit_of_profile (claspWord.take 1) 2 left ((claspWord.drop 1).take 1) 1
    middle ((claspWord.drop 2).take 1) 0
    right (claspWord.drop 3) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) 12 _ writhe
  rw [sample_clasp_profile]
  exact sample_boxes

end Jones.EKT
