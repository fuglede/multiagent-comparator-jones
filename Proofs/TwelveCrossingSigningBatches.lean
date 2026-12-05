import Proofs.PackedTwelveProfileCertificate

/-! Assemble independent signing batches into a checked order certificate. -/

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

structure CheckedSigningEntries (entries : List Entry) : Prop where
  hints : entries.all hintsChecked = true
  cover : signedCover entries
  replays : entries.all replayWordsChecked = true

theorem CheckedSigningEntries.append {left right : List Entry}
    (l : CheckedSigningEntries left) (r : CheckedSigningEntries right) :
    CheckedSigningEntries (left ++ right) :=
  ⟨by simp only [List.all_append, l.hints, r.hints, Bool.and_self],
    (signedCover_append_iff left right).mpr ⟨l.cover, r.cover⟩,
    by simp only [List.all_append, l.replays, r.replays, Bool.and_self]⟩

theorem CheckedSigningEntries.of_signings {rows : List SigningEntry}
    (hints : (rows.map Prod.fst).all hintsChecked = true)
    (eligible : rows.all signingsChecked = true)
    (cover : rows.all unreplayedChecked = true)
    (replays : (rows.map Prod.fst).all replayWordsChecked = true) :
    CheckedSigningEntries (rows.map Prod.fst) :=
  ⟨hints, signedCover_of_checkedUnreplayed eligible cover, replays⟩

theorem CheckedSigningEntries.certify {entries : List Entry} {orders : List (List Nat)}
    (checks : CheckedSigningEntries entries) (listedOrders : orders = entries.map Prod.fst) :
    ∀ r ∈ orders, ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover listedOrders checks.hints checks.cover checks.replays

end Jones.TwelveCrossing.PackedProfiles
