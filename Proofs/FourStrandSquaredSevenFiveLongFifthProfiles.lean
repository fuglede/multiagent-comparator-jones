import Proofs.FourStrandSquaredSevenFiveLong

/-! Packed-band sign restrictions at the two remaining position representatives. -/

namespace Jones.TL₄.FoldKernelTransfer

private def fifthProfile (first : Bool) (w : List Int) : Bool :=
  (w[3]!.sign * w[5]!.sign == -1) &&
    (w[4]!.sign == w[0]!.sign * w[1]!.sign * w[3]!.sign) &&
    (if first then w[1]!.sign * w[6]!.sign == 1 else w[0]!.sign * w[2]!.sign == -1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem fifthProfiles_checked (first : Bool) :
    (sevenFiveLongPairSurvivors (if first then 0 else 1) 4).all (fifthProfile first) = true := by
  cases first <;> decide +kernel

/-- The fourth and sixth signs are opposite, and the fifth sign is the
product of the first, second, and fourth signs. The remaining constraint
pairs the second and last signs or the first and third signs by position. -/
theorem squared_first_seven_unitJones_fiveLong_fifth_profile
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (first : Bool)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = (if first then 0 else 1) ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    d.signedCopies*f.signedCopies < 0 ∧
      e.signedCopies.sign = a.signedCopies.sign*b.signedCopies.sign*d.signedCopies.sign ∧
      (if first then 0 < b.signedCopies*g.signedCopies else a.signedCopies*c.signedCopies < 0) := by
  let clip := capSquaredExponent 3
  have survived := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor (if first then 0 else 1) 4 bounds unit
  have profile := List.all_eq_true.mp (fifthProfiles_checked first) _ survived
  change (((clip d.signedCopies).sign*(clip f.signedCopies).sign == -1) &&
    ((clip e.signedCopies).sign == (clip a.signedCopies).sign*(clip b.signedCopies).sign*(clip d.signedCopies).sign) &&
    (if first then (clip b.signedCopies).sign*(clip g.signedCopies).sign == 1 else
      (clip a.signedCopies).sign*(clip c.signedCopies).sign == -1)) = true at profile
  have clipped (n : Int) : (clip n).sign=n.sign := capSquaredExponent_sign 3 (by decide : 0 < (3 : Nat)) n
  simp only [clipped,Bool.and_eq_true,beq_iff_eq,← Int.sign_mul,
    Int.sign_eq_neg_one_iff_neg] at profile
  refine ⟨profile.1.1,by simpa only [Int.sign_mul] using profile.1.2,?_⟩
  cases first
  · apply Int.neg_of_sign_eq_neg_one
    simpa [Int.sign_mul] using profile.2
  · apply Int.pos_of_sign_eq_one
    simpa [Int.sign_mul] using profile.2

end Jones.TL₄.FoldKernelTransfer
