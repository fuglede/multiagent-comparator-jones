import Proofs.FourteenCrossingSignedCover

/-! Three unsigned representatives suffice for the seven-strand 3, 2, 2, 2, 2, 3 profile. -/

namespace Jones.FourteenCrossing.Seven322223

open AdjacentProjection ThirteenCrossing

private def first : List Nat := [0,0,1,0,3,2,1,4,3,2,5,4,5,5]
private def second : List Nat := [0,0,1,0,2,1,5,4,3,2,5,5,4,3]
private def third : List Nat := [0,0,1,0,2,1,5,4,3,2,5,4,3,5]

def representatives : List (List Nat) := [first,second,third]

private def routes : List (List Nat × List HeadCycle × List Nat) := [
  ([0,0,1,0,3,2,1,5,4,3,2,5,4,5], [.expose 6], first),
  (first, [], first),
  (second, [], second),
  (third, [], third),
  ([0,0,1,0,2,1,4,3,2,5,5,4,3,5], [.insert 5], second),
  ([0,0,1,0,2,1,4,3,2,5,4,3,5,5], [.insert 5], third),
  ([0,0,1,0,2,1,3,2,5,5,4,3,5,4], [.insert 5,.insert 5], second),
  ([0,0,1,0,2,1,3,2,5,4,3,5,5,4], [.insert 5,.insert 5], third),
  ([0,0,1,0,2,1,3,2,5,4,3,5,4,5], [.insert 7,.insert 5,.insert 5], second),
  ([0,0,1,0,2,1,3,2,4,3,5,5,4,5], [.insert 7,.insert 5,.insert 5], third),
  ([0,0,1,0,2,1,3,2,4,3,5,4,5,5], [.insert 7,.insert 7,.insert 5,.insert 5], second)]

private theorem orders_eq : ordersFor 6 [3,2,2,2,2,3] = routes.map Prod.fst := by
  rw [ordersFor_eq_reflectedSeeds 6 2 _ (by decide) (by decide)]
  decide +kernel

private theorem routes_checked : routes.all (fun (source,edits,target) =>
    (source.all (fun i => decide (i < 6)) && decide (source.length ≤ 14)) &&
      replayHeadCycles edits source == some target && representatives.contains target) = true := by
  decide +kernel

/-- Every packed signing in the profile is detected at shorter length or
is Markov equivalent to a packed signing of one of the three representatives. -/
theorem reduce_to_representatives {r : List Nat} (listed : r ∈ ordersFor 6 [3,2,2,2,2,3])
    {hints : List LoweringHint} {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 r hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ ∃ target ∈ representatives, ∃ v ∈ signedPackedCandidates 6 target [],
      IsKnot ⟨6,v⟩ ∧ jonesCoefficient ⟨6,v⟩ = oneCoefficient ∧ MarkovEquivalent ⟨6,w⟩ ⟨6,v⟩ := by
  rw [orders_eq] at listed
  obtain ⟨⟨source,edits,target⟩,route,rfl⟩ := List.mem_map.mp listed
  obtain ⟨checks,representative⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp routes_checked _ route)
  obtain ⟨bounds,accepted⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨bounded,length⟩ := Bool.and_eq_true_iff.mp bounds
  have bound : ∀ i ∈ source, i < 6 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)
  rcases transport_packedSigning (.inr rfl) bound (of_decide_eq_true length)
      (beq_iff_eq.mp accepted) eligible knot unit with done | ⟨v,signing,vKnot,vUnit,move⟩
  · exact .inl done
  · exact .inr ⟨target,List.contains_iff_mem.mp representative,v,signing,vKnot,vUnit,move⟩

end Jones.FourteenCrossing.Seven322223
