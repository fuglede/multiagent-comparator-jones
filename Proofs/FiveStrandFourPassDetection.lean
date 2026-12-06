import Proofs.FiveStrandFourPassReplays
import Proofs.MatchingJonesEvaluation

/-!
# Detection for all signings of the five-strand four-pass order

The packed sign cube rejects all signings outside the orbits of the
checked replay table and the selected balanced signings. The bitwise
inclusion check compares all signings at once.
-/

namespace Jones.FiveStrandFourPass

open BoundaryMatchingTransfer
open PackedMatchingArithmetic PackedDigits

private def balancedHalves : List (Half × Half) := [
  (1,239), (1,254), (2,223), (3,222), (3,237), (4,251), (5,175), (6,189),
  (6,249), (7,173), (8,247), (9,231), (10,125), (10,245), (11,79), (12,123),
  (12,243), (13,167), (24,231), (25,230), (26,94), (27,78), (27,198), (27,228),
  (28,107), (28,227), (29,226), (34,221), (35,205), (41,214), (43,92), (51,204)
]

private def countPositive (m : Masks) (i : Fin 4) : Nat :=
  (List.finRange 4).countP (positive m i)

private theorem balancedHalves_checked : balancedHalves.all (fun (u,v) =>
    (List.finRange 4).all fun i => countPositive (ofHalves u v) i == 2) = true := by
  decide +kernel

private def coveredMasks : List Masks :=
  (replayedHalves ++ balancedHalves).flatMap fun (u,v) => orbit (ofHalves u v)

private theorem detects_of_covered {m : Masks} (covered : m ∈ coveredMasks) : Detects m := by
  obtain ⟨⟨u,v⟩,member,related⟩ := List.mem_flatMap.mp covered
  rcases List.mem_append.mp member with replayed | balanced
  · exact detects_of_replayed_orbit replayed related
  · have allCounts := List.all_eq_true.mp balancedHalves_checked (u,v) balanced
    have detects := detects_of_balanced (ofHalves u v) fun i =>
      beq_iff_eq.mp (List.all_eq_true.mp allCounts i (List.mem_finRange i))
    exact (detects_iff_of_orbit related).mpr detects

private theorem index_append (u v : BraidWord 4) :
    signingIndex (u ++ v) = signingIndex u * 2^v.length + signingIndex v := by
  induction u with
  | nil => simp [signingIndex]
  | cons c u ih =>
    cases h : c.sign <;>
      simp only [List.cons_append, signingIndex, h, reduceCtorEq, ite_true, ite_false, Nat.zero_add,
        List.length_append, Nat.pow_add, ih, Nat.add_mul, Nat.add_assoc]

private def passIndex (m : Fin 16) : Nat :=
  (#v[15,7,11,3,13,5,9,1,14,6,10,2,12,4,8,0] : Vector Nat 16).get m

private theorem passIndex_correct (m : Fin 16) : signingIndex (FiveStrandSignedPass.pass m) = passIndex m := by
  revert m
  decide +kernel

private theorem pass_length (m : Fin 16) : (FiveStrandSignedPass.pass m).length = 4 := by
  have length := congrArg List.length (FiveStrandSignedPass.pass_indices m)
  simpa only [List.length_map,List.length_finRange] using length

private def maskIndex (m : Masks) : Nat :=
  4096*passIndex (m.get 0) + 256*passIndex (m.get 1) + 16*passIndex (m.get 2) + passIndex (m.get 3)

private theorem maskIndex_correct (m : Masks) : maskIndex m = signingIndex (word m) := by
  simp only [maskIndex,word,index_append,pass_length,passIndex_correct]
  omega

private def denseMask : List Nat → Nat
  | [] => 0
  | i :: rest => 2^i ||| denseMask rest

private theorem denseMask_at (indices : List Nat) (i : Nat) :
    (denseMask indices).testBit i = true ↔ i ∈ indices := by
  induction indices with
  | nil => simp [denseMask]
  | cons j rest ih =>
    rw [denseMask,Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    simp only [eq_comm]

-- Build a dense mask first, then spread it into guard lanes by halves.
private def spreadGuards : Nat → Nat → Nat
  | 0, dense => if dense.testBit 0 then payload else 0
  | depth+1, dense =>
    if dense = 0 then 0 else
      let half := 2^depth
      spreadGuards depth (dense % 2^half) |||
        (spreadGuards depth (dense >>> half) <<< (laneWidth*half))

private theorem spreadGuards_high (depth dense bit : Nat)
    (above : laneWidth*2^depth ≤ bit) : (spreadGuards depth dense).testBit bit = false := by
  induction depth generalizing dense bit with
  | zero =>
    have different : payloadWidth ≠ bit := by
      unfold laneWidth at above
      unfold payloadWidth
      simp only [Nat.pow_zero,Nat.mul_one] at above
      omega
    cases h : dense.testBit 0 <;> simp [spreadGuards,h,payload,different]
  | succ depth ih =>
    by_cases zero : dense = 0
    · simp [spreadGuards,zero]
    · have low : laneWidth*2^depth ≤ bit := by
        rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add] at above
        omega
      have high : laneWidth*2^depth ≤ bit-laneWidth*2^depth := by
        rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add] at above
        omega
      simp only [spreadGuards,ite_eq_right zero,Nat.testBit_or,Nat.testBit_shiftLeft,
        ih _ _ low,ih _ _ high,Bool.and_false,Bool.or_false]

private theorem spreadGuards_at (depth dense i : Nat) (bound : i < 2^depth) :
    (spreadGuards depth dense).testBit (laneWidth*i+payloadWidth) = dense.testBit i := by
  induction depth generalizing dense i with
  | zero =>
    have : i = 0 := by simpa using bound
    subst i
    cases h : dense.testBit 0 <;> simp [spreadGuards,h,payload]
  | succ depth ih =>
    by_cases zero : dense = 0
    · simp [spreadGuards,zero]
    · rw [spreadGuards,ite_eq_right zero,Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases low : i < 2^depth
      · have lowBit : ¬ laneWidth*2^depth ≤ laneWidth*i+payloadWidth := by
          unfold laneWidth payloadWidth
          omega
        simp only [decide_eq_false lowBit,Bool.false_and,Bool.or_false,ih _ _ low,
          Nat.testBit_mod_two_pow,decide_eq_true low,Bool.true_and]
      · have high : 2^depth ≤ i := Nat.le_of_not_gt low
        have highBit : laneWidth*2^depth ≤ laneWidth*i+payloadWidth := by
          unfold laneWidth payloadWidth
          omega
        have smaller : i-2^depth < 2^depth := by
          rw [Nat.pow_succ,Nat.mul_two] at bound
          omega
        have bitDiff : laneWidth*i+payloadWidth - laneWidth*2^depth = laneWidth*(i-2^depth)+payloadWidth := by
          unfold laneWidth payloadWidth
          omega
        rw [spreadGuards_high _ _ _ highBit, decide_eq_true highBit, bitDiff]
        simp only [Bool.true_and, Bool.false_or, ih _ _ smaller, Nat.testBit_shiftRight,
          Nat.add_sub_of_le high]

private def order : List (Fin 4) := FiveStrandSignedPass.indexOrder

private def candidateGuard : Nat := spreadGuards order.length (denseMask (coveredMasks.map maskIndex))

set_option maxHeartbeats 6000000 in
private theorem cube_covered :
    unitAtTwoCube order &&& (repeated laneWidth payload order.length ^^^ candidateGuard) = 0 := by
  decide +kernel

private theorem fullGuard_at {index : Nat} (bound : index < 2^order.length) :
    (repeated laneWidth payload order.length).testBit (laneWidth*index+payloadWidth) = true := by
  let lanesInOrder := List.replicate (2^order.length) ()
  have length : lanesInOrder.length = 2^order.length := List.length_replicate
  have atIndex : lanesInOrder[index]? = some () := List.getElem?_replicate_of_lt bound
  rw [← lanes_const_of_length lanesInOrder order.length payload length]
  rw [testBit_guard_lane _ _ (fun _ _ => by decide +kernel) atIndex]
  exact Nat.testBit_two_pow_self

/-- The Jones polynomial detects the unknot for every signing of the four ascending five-strand passes. -/
theorem detects (m : Masks) : Detects m := by
  intro unit
  have screen := unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
    Strands5.loops_le_one (word m) unit
  have shape : (word m).map Crossing.index = order := word_indices m
  let index := signingIndex (word m)
  let bit := laneWidth*index+payloadWidth
  have set : (unitAtTwoCube order).testBit bit = true := testBit_unitAtTwoCube_of_unitAtTwo shape screen
  have bound : index < 2^order.length := by
    have len : (word m).length = order.length := (List.length_map _).symm.trans (congrArg List.length shape)
    simpa only [index,len] using signingIndex_lt (word m)
  have restricted := congrArg (fun n : Nat => n.testBit bit) cube_covered
  have included : candidateGuard.testBit bit = true := by
    simp only [Nat.testBit_and, Nat.testBit_xor, set, bit, fullGuard_at bound, Nat.zero_testBit,
      Bool.true_and] at restricted
    cases h : candidateGuard.testBit (laneWidth*index+payloadWidth) <;> simp_all [bit]
  have indexGuard : (denseMask (coveredMasks.map maskIndex)).testBit index = true := by
    rw [← spreadGuards_at order.length _ index bound]
    exact included
  have idxPresent := (denseMask_at (coveredMasks.map maskIndex) index).mp indexGuard
  obtain ⟨other,member,same⟩ := List.mem_map.mp idxPresent
  have sameWord : word other = word m := eq_of_signingIndex_eq
    ((word_indices other).trans (word_indices m).symm) ((maskIndex_correct other).symm.trans same)
  have done := detects_of_covered member
  change IsUnknot ⟨4,word m⟩
  change jonesCoefficient ⟨4,word m⟩ = oneCoefficient at unit
  rw [← sameWord] at unit ⊢
  exact done unit

private theorem passIndex_surjective : ∀ i : Fin 16, ∃ m : Fin 16,
    signingIndex (FiveStrandSignedPass.pass m) = i.val := by
  decide +kernel

/-- Every word with this unsigned order is represented by four pass masks. -/
theorem exists_masks_of_indices (w : BraidWord 4) (shape : w.map Crossing.index = FiveStrandSignedPass.indexOrder) :
    ∃ m : Masks, word m = w := by
  let i := signingIndex w
  have size : FiveStrandSignedPass.indexOrder.length = 16 := by decide +kernel
  have len : w.length = 16 := by
    have length := congrArg List.length shape
    simpa only [List.length_map,size] using length
  have small : i < 65536 := by simpa only [i,len] using signingIndex_lt w
  let a : Fin 16 := ⟨i/4096,by omega⟩
  let b : Fin 16 := ⟨i/256 % 16,Nat.mod_lt _ (by decide)⟩
  let c : Fin 16 := ⟨i/16 % 16,Nat.mod_lt _ (by decide)⟩
  let d : Fin 16 := ⟨i % 16,Nat.mod_lt _ (by decide)⟩
  have digits : 4096*a.val + 256*b.val + 16*c.val + d.val = i := by
    dsimp [a,b,c,d]
    omega
  obtain ⟨ma,ha⟩ := passIndex_surjective a
  obtain ⟨mb,hb⟩ := passIndex_surjective b
  obtain ⟨mc,hc⟩ := passIndex_surjective c
  obtain ⟨md,hd⟩ := passIndex_surjective d
  refine ⟨#v[ma,mb,mc,md],eq_of_signingIndex_eq ((word_indices _).trans shape.symm) ?_⟩
  change signingIndex
    (FiveStrandSignedPass.pass ma ++ FiveStrandSignedPass.pass mb ++
      FiveStrandSignedPass.pass mc ++ FiveStrandSignedPass.pass md) = i
  simp only [index_append, pass_length, ha,hb,hc,hd]
  omega

/-- Jones detection for every braid word with the four ascending five-strand passes as its unsigned order. -/
theorem detects_for_order (w : BraidWord 4) (shape : w.map Crossing.index = FiveStrandSignedPass.indexOrder)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  obtain ⟨m,rfl⟩ := exists_masks_of_indices w shape
  exact detects m unit

end Jones.FiveStrandFourPass
