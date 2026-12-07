import Proofs.FourStrandSquaredSevenFourLongEndpointCertificate
import Proofs.FourStrandSquaredSevenFiveLongEndPrefixDetection

/-! The area and alternating difference exclude three short endpoint runs. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- A seven-run alternating squared seed with four longer runs has nonunit
Jones polynomial in the given fifth power if the first, sixth, and seventh
runs are short. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fourLong_endpoints
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([0,5,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let z := a.signedCopies+c.signedCopies+e.signedCopies+g.signedCopies-
    (b.signedCopies+d.signedCopies+f.signedCopies)
  have ⟨sa,sf,sg⟩ := squared_first_seven_unitJones_fourLong_endpoint_signs
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  change z=0 ∨ z=1 at diff
  have zValue : z=1+c.signedCopies+e.signedCopies+1-(b.signedCopies+d.signedCopies+(-1)) := by
    dsimp [z]
    rw [sa,sf,sg]
  rw [sa,sf,Int.one_mul,Int.add_mul,Int.one_mul,Int.mul_neg_one] at area
  have product : c.signedCopies*d.signedCopies=z-2 := by omega
  have clong : 3 ≤ c.copies := bounds 2
  have dlong : 3 ≤ d.copies := bounds 3
  have magnitude : 9 ≤ (c.signedCopies*d.signedCopies).natAbs := by
    rw [Int.natAbs_mul,c.signedCopies_natAbs,d.signedCopies_natAbs]
    exact Nat.mul_le_mul clong dlong
  rcases diff with zero | one
  · rw [product,zero] at magnitude
    exact (by decide : ¬ 9 ≤ ((0:Int)-2).natAbs) magnitude
  · rw [product,one] at magnitude
    exact (by decide : ¬ 9 ≤ ((1:Int)-2).natAbs) magnitude

end Jones.TL₄.FoldKernelTransfer
