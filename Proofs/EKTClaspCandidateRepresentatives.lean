import Proofs.EKTClaspDyadicPoints

/-! Match unit-Jones clasp words to representatives with checked planar
reductions. Arbitrary sign lists at a site cancel to their net twist. -/

namespace Jones.EKT

local infix:50 " ≈ₐ " => SignedArtin.Equivalent

private theorem signedTwist_ofNat (k : Nat) : signedTwist (k : Int) = List.replicate k .positive := by
  have nonnegative : ¬ ((k : Int) < 0) := by omega
  simp [signedTwist,nonnegative]

private theorem signedTwist_negSucc (k : Nat) :
    signedTwist (Int.negSucc k) = List.replicate (k+1) .negative := by
  simp [signedTwist]

private theorem crossing_twist_normalize (i : Fin 3) (s : Sign) (n : Int) :
    ⟨i,s⟩ :: twistBlock i (signedTwist n) ≈ₐ twistBlock i (signedTwist (s.exponent+n)) := by
  cases n with
  | ofNat k =>
    change ⟨i,s⟩ :: twistBlock i (signedTwist (k : Int)) ≈ₐ twistBlock i (signedTwist (s.exponent+(k : Int)))
    cases s with
    | positive =>
      have length : 1 + (k : Int) = ((k+1 : Nat) : Int) := by omega
      rw [Sign.exponent,length,signedTwist_ofNat,signedTwist_ofNat]
      exact .refl _
    | negative =>
      cases k with
      | zero => exact .refl _
      | succ k =>
        have length : -1 + (k.succ : Int) = (k : Int) := by omega
        rw [Sign.exponent,length,signedTwist_ofNat,signedTwist_ofNat]
        simpa only [List.nil_append,List.cons_append,Sign.flip,twistBlock,List.replicate_succ,List.map_cons] using
          (SignedArtin.Equivalent.step (BraidStep.cancel i .negative)).context []
            ((List.replicate k Sign.positive).map fun s => ⟨i,s⟩)
  | negSucc k =>
    cases s with
    | negative =>
      have length : -1 + Int.negSucc k = Int.negSucc (k+1) := by omega
      rw [Sign.exponent,length,signedTwist_negSucc,signedTwist_negSucc]
      exact .refl _
    | positive =>
      cases k with
      | zero => exact .step (BraidStep.cancel i .positive)
      | succ k =>
        have length : 1 + Int.negSucc k.succ = Int.negSucc k := by omega
        rw [Sign.exponent,length,signedTwist_negSucc,signedTwist_negSucc]
        simpa only [List.nil_append,List.cons_append,Sign.flip,twistBlock,List.replicate_succ,List.map_cons] using
          (SignedArtin.Equivalent.step (BraidStep.cancel i .positive)).context []
            ((List.replicate (k+1) Sign.negative).map fun s => ⟨i,s⟩)

/-- Free cancellation reduces a signed twist block to its net twist. -/
theorem twistBlock_artin_signedTwist (i : Fin 3) (signs : List Sign) :
    twistBlock i signs ≈ₐ twistBlock i (signedTwist (twistWrithe signs)) := by
  induction signs with
  | nil => exact .refl _
  | cons s rest ih =>
    have keep := ih.context [⟨i,s⟩] []
    simp only [List.append_nil,List.cons_append,List.nil_append] at keep
    exact keep.trans (crossing_twist_normalize i s (twistWrithe rest))

/-- The clasp word with a single sign in each twist block. -/
def TripleTwistClasp.wordAtLengths (clasp : TripleTwistClasp) (point : TwistPoint) : BraidWord 3 :=
  clasp.word (signedTwist point.1) (signedTwist point.2.1) (signedTwist point.2.2)

theorem TripleTwistClasp.word_artin_wordAtLengths (clasp : TripleTwistClasp)
    (left middle right : List Sign) : clasp.word left middle right ≈ₐ
      clasp.wordAtLengths (twistWrithe left,twistWrithe middle,twistWrithe right) := by
  let l := signedTwist (twistWrithe left)
  let m := signedTwist (twistWrithe middle)
  let r := signedTwist (twistWrithe right)
  calc
    _ ≈ₐ clasp.word l middle right := by
      unfold TripleTwistClasp.word
      simpa only [l,List.append_assoc] using (twistBlock_artin_signedTwist clasp.firstGap left).context
        clasp.front (clasp.between ++ twistBlock clasp.secondGap middle ++
          clasp.following ++ twistBlock clasp.thirdGap right ++ clasp.tail)
    _ ≈ₐ clasp.word l m right := by
      unfold TripleTwistClasp.word
      simpa only [m,List.append_assoc] using (twistBlock_artin_signedTwist clasp.secondGap middle).context
        (clasp.front ++ twistBlock clasp.firstGap l ++ clasp.between)
        (clasp.following ++ twistBlock clasp.thirdGap right ++ clasp.tail)
    _ ≈ₐ clasp.word l m r := by
      unfold TripleTwistClasp.word
      simpa only [r,List.append_assoc] using (twistBlock_artin_signedTwist clasp.thirdGap right).context
        (clasp.front ++ twistBlock clasp.firstGap l ++ clasp.between ++ twistBlock clasp.secondGap m ++ clasp.following)
        clasp.tail

/-- Find a representative by checking Artin equality with each certified word. -/
def claspRepresentative? (word : BraidWord 3) : Option (BraidWord 3) :=
  claspClassRepresentatives.find? (SignedArtin.rightReverseWalkCheck word · 512)

theorem claspRepresentative_sound {word representative : BraidWord 3}
    (found : claspRepresentative? word = some representative) :
    representative ∈ claspClassRepresentatives ∧ word ≈ₐ representative := by
  unfold claspRepresentative? at found
  have checked := List.find?_some (p := fun target => SignedArtin.rightReverseWalkCheck word target 512) found
  exact ⟨List.mem_of_find?_eq_some found,SignedArtin.rightReverseWalkCheck_sound checked⟩

/-- Verify a representative for each of the supplied twist triples. -/
def TripleTwistClasp.pointsRepresented (clasp : TripleTwistClasp) (points : List TwistPoint) : Bool :=
  points.all fun point => (claspRepresentative? (clasp.wordAtLengths point)).isSome

/-- A completed point classification with checked matches sends any unit
Jones word at those sites to a representative with a planar certificate. -/
theorem claspAtSites_unit_artin_representative (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (top : ClaspDirections) (topFits : claspEndsPair top)
    (bottomFits : claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2)
    (unit : orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient)
    {points : List TwistPoint} (found : claspAtSitesUnitPoints? p q r = some points)
    (checked : (claspAtSites p q r).pointsRepresented points = true) :
    ∃ representative ∈ claspClassRepresentatives,
      (claspAtSites p q r).word left middle right ≈ₐ representative := by
  have member := claspAtSites_unit_mem_unitPoints p q r pq qr left middle right top topFits bottomFits unit found
  let word := (claspAtSites p q r).wordAtLengths (twistWrithe left,twistWrithe middle,twistWrithe right)
  have matched : (claspRepresentative? word).isSome = true := List.all_eq_true.mp checked _ member
  cases foundRep : claspRepresentative? word with
  | none => simp [foundRep] at matched
  | some representative =>
    obtain ⟨representativeMember,artin⟩ := claspRepresentative_sound foundRep
    exact ⟨representative,representativeMember,
      ((claspAtSites p q r).word_artin_wordAtLengths left middle right).trans artin⟩

end Jones.EKT
