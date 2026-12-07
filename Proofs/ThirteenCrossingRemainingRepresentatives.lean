import Proofs.ThirteenCrossingRemainingWords
import Proofs.JonesRowReversal
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link2
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link3
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link4
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link5
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link7
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link9
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link11
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link12
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link13
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link14
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link15
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link16
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link17
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link18
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link19
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link20
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link21
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Link22

/-! Explicit equivalence certificates for the last thirteen-crossing cases. -/

namespace Jones.ThirteenCrossing

open HintedProfiles BraidOrderSymmetry

/-- Representatives of the unresolved thirteen-crossing cases. -/
def pendingThirteenCrossingRepresentatives : List (BraidWord 5) :=
  [pending33232[0]!, pending33232[1]!, pending33232[6]!, pending33232[8]!, pending33232[10]!]

private def DetectionAgreement (a b : Braid) : Prop :=
  (IsKnot a ↔ IsKnot b) ∧ jonesCoefficient a = jonesCoefficient b ∧ (IsUnknot a ↔ IsUnknot b)

private theorem agreement_of_markov {a b : Braid} (move : MarkovEquivalent a b) :
    DetectionAgreement a b :=
  ⟨⟨SingletonCut.isKnot_of_markov move, SingletonCut.isKnot_of_markov move.symm⟩,
    jonesCoefficient_markov move, ⟨move.symm.trans, move.trans⟩⟩

private theorem agreement_reverse (b : Braid) : DetectionAgreement b (reverseWord b) :=
  ⟨(isKnot_reverseWord_iff b).symm, (jonesCoefficient_reverseWord b).symm,
    (isUnknot_reverseWord_iff b).symm⟩

private theorem agreement_trans {a b c : Braid}
    (ab : DetectionAgreement a b) (bc : DetectionAgreement b c) : DetectionAgreement a c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

private theorem agreement2 :
    DetectionAgreement ⟨5, pending33232[2]!⟩ ⟨5, pending33232[0]!⟩ :=
  agreement_of_markov pending33232Link2

private theorem agreement3 :
    DetectionAgreement ⟨5, pending33232[3]!⟩ ⟨5, pending33232[1]!⟩ :=
  agreement_of_markov pending33232Link3

private theorem agreement4 :
    DetectionAgreement ⟨5, pending33232[4]!⟩ ⟨5, pending33232[1]!⟩ :=
  agreement_of_markov pending33232Link4

private theorem agreement5 :
    DetectionAgreement ⟨5, pending33232[5]!⟩ ⟨5, pending33232[0]!⟩ :=
  agreement_of_markov pending33232Link5

private theorem agreement7 :
    DetectionAgreement ⟨5, pending33232[7]!⟩ ⟨5, pending33232[0]!⟩ :=
  agreement_of_markov pending33232Link7

private theorem agreement9 :
    DetectionAgreement ⟨5, pending33232[9]!⟩ ⟨5, pending33232[8]!⟩ :=
  agreement_of_markov pending33232Link9

private theorem agreement11 :
    DetectionAgreement ⟨5, pending33232[11]!⟩ ⟨5, pending33232[10]!⟩ :=
  agreement_of_markov pending33232Link11

private theorem agreement12 :
    DetectionAgreement ⟨5, pending33232[12]!⟩ ⟨5, pending33232[8]!⟩ :=
  agreement_of_markov pending33232Link12

private theorem agreement13 :
    DetectionAgreement ⟨5, pending33232[13]!⟩ ⟨5, pending33232[10]!⟩ :=
  agreement_of_markov pending33232Link13

private theorem agreement14 :
    DetectionAgreement ⟨5, pending33232[14]!⟩ ⟨5, pending33232[8]!⟩ :=
  agreement_of_markov pending33232Link14

private theorem agreement15 :
    DetectionAgreement ⟨5, pending33232[15]!⟩ ⟨5, pending33232[1]!⟩ :=
  agreement_trans (agreement_reverse ⟨5, pending33232[15]!⟩) (agreement_of_markov pending33232Link15)

private theorem agreement16 :
    DetectionAgreement ⟨5, pending33232[16]!⟩ ⟨5, pending33232[0]!⟩ :=
  agreement_trans (agreement_reverse ⟨5, pending33232[16]!⟩) (agreement_of_markov pending33232Link16)

private theorem agreement17 :
    DetectionAgreement ⟨5, pending33232[17]!⟩ ⟨5, pending33232[1]!⟩ :=
  agreement_trans (agreement_of_markov pending33232Link17) agreement15

private theorem agreement18 :
    DetectionAgreement ⟨5, pending33232[18]!⟩ ⟨5, pending33232[0]!⟩ :=
  agreement_trans (agreement_of_markov pending33232Link18) agreement16

private theorem agreement19 :
    DetectionAgreement ⟨5, pending33232[19]!⟩ ⟨5, pending33232[6]!⟩ :=
  agreement_trans (agreement_reverse ⟨5, pending33232[19]!⟩) (agreement_of_markov pending33232Link19)

private theorem agreement20 :
    DetectionAgreement ⟨5, pending33232[20]!⟩ ⟨5, pending33232[0]!⟩ :=
  agreement_trans (agreement_of_markov pending33232Link20) agreement16

private theorem agreement21 :
    DetectionAgreement ⟨5, pending33232[21]!⟩ ⟨5, pending33232[1]!⟩ :=
  agreement_trans (agreement_of_markov pending33232Link21) agreement15

private theorem agreement22 :
    DetectionAgreement ⟨5, pending33232[22]!⟩ ⟨5, pending33232[1]!⟩ :=
  agreement_trans (agreement_of_markov pending33232Link22) agreement15

private theorem pendingWord_rep (w : BraidWord 5) (member : w ∈ pendingThirteenCrossingWords)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) :
    ∃ v ∈ pendingThirteenCrossingRepresentatives,
      IsKnot ⟨5,v⟩ ∧ jonesCoefficient ⟨5,v⟩ = oneCoefficient ∧ (IsUnknot ⟨5,w⟩ ↔ IsUnknot ⟨5,v⟩) := by
  change w ∈
    [pending33232[0]!, pending33232[1]!, pending33232[2]!, pending33232[3]!,
     pending33232[4]!, pending33232[5]!, pending33232[6]!, pending33232[7]!,
     pending33232[8]!, pending33232[9]!, pending33232[10]!, pending33232[11]!,
     pending33232[12]!, pending33232[13]!, pending33232[14]!, pending33232[15]!,
     pending33232[16]!, pending33232[17]!, pending33232[18]!, pending33232[19]!,
     pending33232[20]!, pending33232[21]!, pending33232[22]!] at member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pending33232[0]!, by decide +kernel, knot, unit, Iff.rfl⟩
  · exact ⟨pending33232[1]!, by decide +kernel, knot, unit, Iff.rfl⟩
  · exact ⟨pending33232[0]!, by decide +kernel, agreement2.1.mp knot,
      agreement2.2.1.symm.trans unit, agreement2.2.2⟩
  · exact ⟨pending33232[1]!, by decide +kernel, agreement3.1.mp knot,
      agreement3.2.1.symm.trans unit, agreement3.2.2⟩
  · exact ⟨pending33232[1]!, by decide +kernel, agreement4.1.mp knot,
      agreement4.2.1.symm.trans unit, agreement4.2.2⟩
  · exact ⟨pending33232[0]!, by decide +kernel, agreement5.1.mp knot,
      agreement5.2.1.symm.trans unit, agreement5.2.2⟩
  · exact ⟨pending33232[6]!, by decide +kernel, knot, unit, Iff.rfl⟩
  · exact ⟨pending33232[0]!, by decide +kernel, agreement7.1.mp knot,
      agreement7.2.1.symm.trans unit, agreement7.2.2⟩
  · exact ⟨pending33232[8]!, by decide +kernel, knot, unit, Iff.rfl⟩
  · exact ⟨pending33232[8]!, by decide +kernel, agreement9.1.mp knot,
      agreement9.2.1.symm.trans unit, agreement9.2.2⟩
  · exact ⟨pending33232[10]!, by decide +kernel, knot, unit, Iff.rfl⟩
  · exact ⟨pending33232[10]!, by decide +kernel, agreement11.1.mp knot,
      agreement11.2.1.symm.trans unit, agreement11.2.2⟩
  · exact ⟨pending33232[8]!, by decide +kernel, agreement12.1.mp knot,
      agreement12.2.1.symm.trans unit, agreement12.2.2⟩
  · exact ⟨pending33232[10]!, by decide +kernel, agreement13.1.mp knot,
      agreement13.2.1.symm.trans unit, agreement13.2.2⟩
  · exact ⟨pending33232[8]!, by decide +kernel, agreement14.1.mp knot,
      agreement14.2.1.symm.trans unit, agreement14.2.2⟩
  · exact ⟨pending33232[1]!, by decide +kernel, agreement15.1.mp knot,
      agreement15.2.1.symm.trans unit, agreement15.2.2⟩
  · exact ⟨pending33232[0]!, by decide +kernel, agreement16.1.mp knot,
      agreement16.2.1.symm.trans unit, agreement16.2.2⟩
  · exact ⟨pending33232[1]!, by decide +kernel, agreement17.1.mp knot,
      agreement17.2.1.symm.trans unit, agreement17.2.2⟩
  · exact ⟨pending33232[0]!, by decide +kernel, agreement18.1.mp knot,
      agreement18.2.1.symm.trans unit, agreement18.2.2⟩
  · exact ⟨pending33232[6]!, by decide +kernel, agreement19.1.mp knot,
      agreement19.2.1.symm.trans unit, agreement19.2.2⟩
  · exact ⟨pending33232[0]!, by decide +kernel, agreement20.1.mp knot,
      agreement20.2.1.symm.trans unit, agreement20.2.2⟩
  · exact ⟨pending33232[1]!, by decide +kernel, agreement21.1.mp knot,
      agreement21.2.1.symm.trans unit, agreement21.2.2⟩
  · exact ⟨pending33232[1]!, by decide +kernel, agreement22.1.mp knot,
      agreement22.2.1.symm.trans unit, agreement22.2.2⟩

/-- Every unresolved case with at most thirteen crossings reduces to one of the listed representatives. -/
theorem reduce_thirteen_to_pending_representatives (b : Braid) (length : b.word.length ≤ 13)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ w ∈ pendingThirteenCrossingRepresentatives,
      IsKnot ⟨5,w⟩ ∧ jonesCoefficient ⟨5,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨5,w⟩) := by
  rcases reduce_thirteen_to_pending_words b length knot unit with done | ⟨w, listed, wKnot, wUnit, equiv⟩
  · exact .inl done
  · obtain ⟨v, member, vKnot, vUnit, same⟩ := pendingWord_rep w listed wKnot wUnit
    exact .inr ⟨v, member, vKnot, vUnit, equiv.trans same⟩

end Jones.ThirteenCrossing
