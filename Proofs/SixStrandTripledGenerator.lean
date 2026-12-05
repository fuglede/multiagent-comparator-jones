import Proofs.SixGapPassOrders
import Proofs.GeneratorRepetition

/-!
# Removing one occurrence from a tripled generator on six strands
-/

namespace Jones.AdjacentProjection

open OverlapPartition

/-- The leading index and common pass order, restricted to those
whose unsigned closure permutation has one cycle. -/
def sixStrandPassShapes : List (Fin 5 × List (Fin 5)) :=
  ((List.finRange 5).flatMap fun j => fiveGapOrders.map fun order => (j,order)).filter fun shape =>
    ClosurePermutation.cycleCount (shape.1 :: (shape.2 ++ shape.2)) == 1

theorem sixStrandPassShapes_length : sixStrandPassShapes.length = 64 := by decide +kernel

/-- A six-strand word of eleven crossings without singletons or a
separated seam is Markov equivalent to one crossing followed by two
signed passes, among sixty-four unsigned shapes. -/
theorem six_strand_one_crossing_and_two_passes (w : BraidWord 5) (knot : IsKnot ⟨5,w⟩)
    (length : w.length = 11)
    (repeated : ∀ i : Fin 5, (w.map Crossing.index).count i ≥ 2)
    (unseparated : ∀ split : Nat, 0 < split ∧ split < 5 → ¬ SeparatedAt split w) :
    ∃ (j : Fin 5) (s : Sign) (order : List (Fin 5)) (first last : Fin 5 → Sign),
      (j,order) ∈ sixStrandPassShapes ∧ MarkovEquivalent ⟨5,w⟩
        ⟨5,⟨j,s⟩ :: (signedWord first order ++ signedWord last order)⟩ := by
  obtain ⟨extra,len,counts⟩ := GeneratorRepetition.extra_indices_after_two ⟨5,w⟩ knot (fun i once => by
    change (w.map Crossing.index).count i = 1 at once
    have := repeated i
    omega)
  change w.length = 2*5 + extra.length at len
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show extra.length = 1 by omega)
  have three : (w.map Crossing.index).count j = 3 := by simpa using counts j
  have two (i : Fin 5) (different : i ≠ j) : (w.map Crossing.index).count i = 2 := by
    simpa [List.count_cons_of_ne different.symm] using counts i
  obtain ⟨front,back,s,eq,double,interleaved⟩ :=
    exists_interleaved_after_removing_tripled w j three two unseparated
  have rotatedDouble (i : Fin 5) : ((back ++ front).map Crossing.index).count i = 2 := by
    simpa only [List.map_append, List.count_append, Nat.add_comm] using double i
  have rotatedInterleaved (split : Nat) (inside : 0 < split ∧ split < 5) :
      InterleavesAt split (back ++ front) := interleavesAt_cycle split front back (interleaved split inside)
  obtain ⟨order,first,last,all,_,move⟩ :=
    interleaved_two_passes (back ++ front) rotatedDouble rotatedInterleaved
  obtain ⟨rep,listed,canonical⟩ := fiveGap_pass_representative order all first last
  have rotation : MarkovEquivalent ⟨5,front ++ ⟨j,s⟩ :: back⟩ ⟨5,⟨j,s⟩ :: (back ++ front)⟩ :=
    .step (.cycle front (⟨j,s⟩ :: back))
  have lifted := ((move.trans canonical).context [⟨j,s⟩] []).markov
  let word : BraidWord 5 := ⟨j,s⟩ :: (signedWord first rep ++ signedWord last rep)
  have normalized : MarkovEquivalent ⟨5,w⟩ ⟨5,word⟩ :=
    eq ▸ rotation.trans (by simpa [word] using lifted)
  have oneCycle := (ClosurePermutation.componentCount_eq_cycleCount word).symm.trans
    (SingletonCut.isKnot_of_markov normalized knot)
  have unsignedOne : ClosurePermutation.cycleCount (j :: (rep ++ rep)) = 1 := by
    simpa [word,signedWord,List.map_append,List.map_map,Function.comp_def] using oneCycle
  have listedShape : (j,rep) ∈ sixStrandPassShapes :=
    List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_map_of_mem listed⟩,beq_iff_eq.mpr unsignedOne⟩
  exact ⟨j,s,rep,first,last,listedShape,normalized⟩

end Jones.AdjacentProjection
