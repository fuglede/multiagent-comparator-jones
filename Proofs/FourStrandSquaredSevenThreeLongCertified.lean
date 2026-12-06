import Proofs.FourStrandSquaredSevenThreeLongDetection
import Proofs.FourStrandSquaredSevenThreeLongSlice012Pairs
import Proofs.FourStrandSquaredSevenThreeLongSlice013Tight
import Proofs.FourStrandSquaredSevenThreeLongSlice014Pairs
import Proofs.FourStrandSquaredSevenThreeLongSlice015Grouped
import Proofs.FourStrandSquaredSevenThreeLongSlice016Residue
import Proofs.FourStrandSquaredSevenThreeLongSlice023Tight
import Proofs.FourStrandSquaredSevenThreeLongSlice024Complete
import Proofs.FourStrandSquaredSevenThreeLongSlice025Tight
import Proofs.FourStrandSquaredSevenThreeLongSlice026Complete
import Proofs.FourStrandSquaredSevenThreeLongSlice034Pairs
import Proofs.FourStrandSquaredSevenThreeLongSlice036Pairs
import Proofs.FourStrandSquaredSevenThreeLongSlice046Bounded
import Proofs.FourStrandSquaredSevenThreeLongSlice056Residue
import Proofs.FourStrandSquaredSevenThreeLongSlice123Pairs
import Proofs.FourStrandSquaredSevenThreeLongSlice124Bounded
import Proofs.FourStrandSquaredSevenThreeLongSlice126Bounded
import Proofs.FourStrandSquaredSevenThreeLongSlice136Bounded
import Proofs.FourStrandSquaredSevenThreeLongSlice146Bounded
import Proofs.FourStrandSquaredSevenThreeLongSlice236Pairs

/-! Combine the modular and derivative certificates for three longer runs. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The representative position triples with checked exclusions. -/
def sevenThreeLongCertifiedRepresentatives : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),
   (0,2,6),(0,3,4),(0,3,6),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,6),
   (1,3,6),(1,4,6),(2,3,6)]

/-- Each listed triple has its first-to-first Jones obstruction. -/
theorem sevenThreeLongCertifiedExclusion (i j k : Fin 7)
    (mem : (i,j,k) ∈ sevenThreeLongCertifiedRepresentatives) : SevenThreeLongExclusion i j k := by
  simp only [sevenThreeLongCertifiedRepresentatives,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact normalized_fifthPower_not_unitJones_of_long012
  · exact normalized_fifthPower_not_unitJones_of_long013
  · exact normalized_fifthPower_not_unitJones_of_long014
  · exact normalized_fifthPower_not_unitJones_of_long015
  · intro v a b c d e f g ha hb hc hd he hf hg positive _ short factor
    exact normalized_fifthPower_not_unitJones_of_long016 v a b c d e f g
      ha hb hc hd he hf hg positive short factor
  · exact normalized_fifthPower_not_unitJones_of_long023
  · exact normalized_fifthPower_not_unitJones_of_long024
  · exact normalized_fifthPower_not_unitJones_of_long025
  · exact normalized_fifthPower_not_unitJones_of_long026
  · exact normalized_fifthPower_not_unitJones_of_long034
  · exact normalized_fifthPower_not_unitJones_of_long036
  · exact normalized_fifthPower_not_unitJones_of_long046
  · intro v a b c d e f g ha hb hc hd he hf hg positive _ short factor
    exact normalized_fifthPower_not_unitJones_of_long056 v a b c d e f g
      ha hb hc hd he hf hg positive short factor
  · exact normalized_fifthPower_not_unitJones_of_long123
  · exact normalized_fifthPower_not_unitJones_of_long124
  · exact normalized_fifthPower_not_unitJones_of_long126
  · exact normalized_fifthPower_not_unitJones_of_long136
  · exact normalized_fifthPower_not_unitJones_of_long146
  · exact normalized_fifthPower_not_unitJones_of_long236

/-- The representatives still needed for the exactly-three-long-runs case. -/
def sevenThreeLongRemainingRepresentatives : List (Fin 7 × Fin 7 × Fin 7) :=
  sevenThreeLongRepresentatives.filter fun triple => !sevenThreeLongCertifiedRepresentatives.contains triple

/-- Exclusions for the remaining representatives finish the exactly-three-long-runs case
in both alternating generator orders. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_remaining_exclusions
    (verified : ∀ i j k : Fin 7, (i,j,k) ∈ sevenThreeLongRemainingRepresentatives → SevenThreeLongExclusion i j k)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  apply normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_exclusions
    _ v a b c d e f g alt positive count factor
  intro i j k mem
  by_cases checked : (i,j,k) ∈ sevenThreeLongCertifiedRepresentatives
  · exact sevenThreeLongCertifiedExclusion i j k checked
  · apply verified i j k
    simp [sevenThreeLongRemainingRepresentatives,mem,checked]

end Jones.TL₄.FoldKernelTransfer
