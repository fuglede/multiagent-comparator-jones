import Proofs.FourteenCrossingSevenAdditionalSignings
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order1Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order2Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order5Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order6Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order7Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order8Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order10Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order11Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order14Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order16Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order17Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order18Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order19Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order20Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order23Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order24Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order25Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order26Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order27Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order28Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order30Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order31Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order32Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order33Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order34Cover
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order35Cover

/-! Seven-strand frontier orders whose signed covers have been checked. -/

namespace Jones.FourteenCrossing.SevenFrontier

open AdjacentProjection ThirteenCrossing

private structure CoveredOrder where
  order : List Nat
  detects : ∀ {w : BraidWord 6},
    w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)) →
    IsKnot ⟨6,w⟩ → jonesCoefficient ⟨6,w⟩ = oneCoefficient → IsUnknot ⟨6,w⟩

private def certificate (order : List Nat) (pending : List (BraidWord 6))
    (checked : pending.all certifiedWords.contains = true)
    (reduces : ∀ {w : BraidWord 6},
      w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)) →
      IsKnot ⟨6,w⟩ → jonesCoefficient ⟨6,w⟩ = oneCoefficient →
        IsUnknot ⟨6,w⟩ ∨ w ∈ pending) : CoveredOrder := by
  refine ⟨order, fun {w} eligible knot unit => ?_⟩
  rcases reduces eligible knot unit with unknotted | listed
  · exact unknotted
  · have member := List.contains_iff_mem.mp (List.all_eq_true.mp checked w listed)
    exact detects ⟨6,w⟩ (List.mem_map_of_mem member) knot unit

private def coveredTable : List CoveredOrder := [
  certificate Order0.order Order0.pending (by decide +kernel) Order0.reduces,
  certificate Order1.order Order1.pending (by decide +kernel) Order1.reduces,
  certificate Order2.order Order2.pending (by decide +kernel) Order2.reduces,
  certificate Order3.order Order3.pending (by decide +kernel) Order3.reduces,
  certificate Order4.order Order4.pending rfl Order4.reduces,
  certificate Order5.order Order5.pending rfl Order5.reduces,
  certificate Order6.order Order6.pending (by decide +kernel) Order6.reduces,
  certificate Order7.order Order7.pending (by decide +kernel) Order7.reduces,
  certificate Order8.order Order8.pending rfl Order8.reduces,
  certificate Order9.order Order9.pending (by decide +kernel) Order9.reduces,
  certificate Order10.order Order10.pending rfl Order10.reduces,
  certificate Order11.order Order11.pending rfl Order11.reduces,
  certificate Order12.order Order12.pending rfl Order12.reduces,
  certificate Order13.order Order13.pending rfl Order13.reduces,
  certificate Order14.order Order14.pending rfl Order14.reduces,
  certificate Order15.order Order15.pending (by decide +kernel) Order15.reduces,
  certificate Order16.order Order16.pending rfl Order16.reduces,
  certificate Order17.order Order17.pending (by decide +kernel) Order17.reduces,
  certificate Order18.order Order18.pending (by decide +kernel) Order18.reduces,
  certificate Order19.order Order19.pending rfl Order19.reduces,
  certificate Order20.order Order20.pending (by decide +kernel) Order20.reduces,
  certificate Order21.order Order21.pending rfl Order21.reduces,
  certificate Order22.order Order22.pending (by decide +kernel) Order22.reduces,
  certificate Order23.order Order23.pending rfl Order23.reduces,
  certificate Order24.order Order24.pending rfl Order24.reduces,
  certificate Order25.order Order25.pending rfl Order25.reduces,
  certificate Order26.order Order26.pending (by decide +kernel) Order26.reduces,
  certificate Order27.order Order27.pending rfl Order27.reduces,
  certificate Order28.order Order28.pending rfl Order28.reduces,
  certificate Order29.order Order29.pending rfl Order29.reduces,
  certificate Order30.order Order30.pending rfl Order30.reduces,
  certificate Order31.order Order31.pending rfl Order31.reduces,
  certificate Order32.order Order32.pending rfl Order32.reduces,
  certificate Order33.order Order33.pending rfl Order33.reduces,
  certificate Order34.order Order34.pending rfl Order34.reduces,
  certificate Order35.order Order35.pending rfl Order35.reduces
]

def coveredOrders : List (List Nat) := coveredTable.map CoveredOrder.order

theorem detectsOrder {order : List Nat} (listed : order ∈ coveredOrders) {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
  exact entry.detects eligible knot unit

end Jones.FourteenCrossing.SevenFrontier
