import Proofs.FiveStrandFourPass
import Proofs.MatchingLaurentEvaluation

/-!
# Checked replays for the unbalanced four-pass representatives

The fixed-width data group signings that share an Artin sequence. Each
hexadecimal natural stores one edit per four digits, with the first
edit in the low digits. Four additional paths use Markov moves.
-/

namespace Jones.FiveStrandFourPass

open BraidMarkovReplayWithCuts
open BoundaryMatchingTransfer

private def fixedData : List (List (Half × Half) × Nat) := [
  ([(1,63), (3,223), (7,221), (24,59)],
    0x2030021100200910002002110020091020300d1100200d1100200d12002),
  ([(1,183), (1,190), (1,237), (5,135), (24,39), (26,56), (26,120), (26,122), (26,218), (37,165)],
    0x1030021000200a1100200212002020300d1100200d1100200d12002),
  ([(1,199), (1,206), (1,207), (1,214), (1,222), (1,223), (1,230), (1,231), (1,246), (1,247),
    (3,30), (3,31), (3,47), (3,63), (3,142), (3,143), (3,158), (3,159), (3,175), (3,190),
    (5,197), (5,209), (7,133), (7,137), (7,141), (7,145), (7,153), (7,157), (24,94), (24,103),
    (24,107), (24,115), (24,123), (24,199), (24,203), (24,219), (28,195), (28,210), (37,197), (37,198),
    (37,212), (53,198)],
    0x20300b1100200b110020091020300d1100200d1100200d12002),
  ([(1,249), (3,205), (3,217)],
    0x30021000200211002002120020031210200a10002002110020091020300d1100200d1100200d12002),
  ([(2,94), (2,122), (24,29), (24,57)],
    0x1030021000200211002003121120031020300d1100200d1000200e131120031),
  ([(2,95), (2,123), (3,93), (3,125), (4,61), (4,121), (4,167), (4,173), (4,175), (5,163),
    (6,113), (6,121), (6,123), (6,125), (7,125), (8,93), (8,205), (10,93), (17,135), (24,163),
    (25,135), (26,27)],
    0x203002100020021100200212002020300d1100200d1000200e131120031),
  ([(2,111), (2,239)],
    0x20300b100020051311200211002007102030021100200211002009100020021100200212002),
  ([(2,158), (2,186), (2,222), (2,250), (4,179), (4,243), (6,177), (6,241), (17,220), (18,156),
    (18,184), (18,220), (19,156), (19,220), (25,28), (25,69), (25,71), (25,76), (25,78), (25,156),
    (25,220), (25,222), (26,76), (26,220), (27,76), (27,156), (29,35), (29,71), (29,99)],
    0x10300c1000200c121120031020300d1100200d1000200e131120071),
  ([(2,159), (2,187), (2,251), (6,185)],
    0x10300c1100200b120020021300202030021100200211002009100020021100200212002),
  ([(2,175)],
    0x10300c110020041200200311002007100020103002100020021100200d1000200210002003131120071),
  ([(2,246), (2,247), (8,213), (8,221), (10,221), (25,73)],
    0x103002100020021010300e11002004100020091000200210002003131120031),
  ([(3,197), (3,209), (26,91)],
    0x103002100020021100200b1000200210002003131120031020300d1100200d1100200d12002),
  ([(3,229)],
    0x10300c11002004100020071000200210002003131120031020300d1100200d1100200d12002),
  ([(3,239), (3,241), (3,246), (5,143), (26,75), (26,78), (26,114), (26,210)],
    0x3002100020021100200212002020300d1100200d1100200d12002),
  ([(4,103), (4,247), (25,90), (25,202), (25,218), (27,74), (27,218)],
    0x1030021000200211002003121120031020300d1100200d1000200e131120071),
  ([(4,107), (4,111), (6,43), (6,47)],
    0x20300b1000200513112009102030021100200b110020021100200b1100200212002),
  ([(4,115), (4,123), (4,227), (4,229), (4,231), (4,239), (6,59), (6,61), (8,229), (11,27),
    (17,197), (17,228), (25,195), (25,197), (25,199), (25,206), (25,226), (25,228), (29,195), (29,196),
    (29,198)],
    0x10300c1000200c121120031020300d1100200d1000200e131120031),
  ([(4,171)],
    0x30021000200211002010300e10002004121120021100200d1000200b10002003131120071),
  ([(4,181), (4,245), (6,245), (6,247)],
    0x10300c1000200c10002006121120031020300d1100200d1000200e131120071),
  ([(4,187)],
    0x20300211002009111020021000200a1010300e110020041211200c1000200d10002003131120071),
  ([(4,189)],
    0x32300a1000200d1010300e11002004100020091000200210002003131120071),
  ([(4,249)],
    0x1030021000200a12002010300e110020041211200c1000200d10002003131120071),
  ([(5,39), (5,45), (5,47), (5,57), (5,167), (5,169), (5,173), (5,181), (5,185), (5,189),
    (5,225), (5,229), (5,231), (5,239), (5,241), (5,245), (7,15), (7,29), (7,37), (7,41),
    (7,45), (7,47), (7,49), (7,57), (7,61), (7,161), (7,165), (7,175), (7,177), (7,181),
    (7,185), (7,229), (7,231), (7,237), (28,43), (28,71), (28,83), (28,90), (28,91), (28,114),
    (28,115), (28,226), (35,149), (35,165), (35,172), (35,173), (35,181), (35,197), (35,198), (35,213),
    (35,214), (51,156), (58,90)],
    0x10300c1000200c131120031020300d1100200d1100200d12002),
  ([(5,43), (6,111), (7,111), (8,189), (9,57), (10,189)],
    0x103002100020021010300e110020041000200910002002100020031311200b1),
  ([(6,45), (6,239)],
    0x2030021000200211002007100020103002100020021100200d1000200210002003131120071),
  ([(8,61)],
    0x20300b1000200c1000200710002002110020021000200311002002120020003002100020021100200212002),
  ([(8,103), (8,107), (8,111), (8,115), (8,123), (8,167), (8,171), (8,175), (8,179), (8,187),
    (8,199), (8,203), (8,207), (8,211), (8,219), (8,227), (8,231), (8,239), (8,243), (9,39),
    (9,47), (9,71), (9,79), (9,167), (9,175), (9,199), (9,207), (10,43), (10,47), (10,59),
    (10,75), (10,79), (10,91), (10,123), (11,47), (11,143), (11,207)],
    0x203002110020021100200510003002100020021100200212002),
  ([(8,121), (9,77), (9,89), (9,205), (9,221)],
    0x30021000200211002003121020031100200510003002100020021100200212002),
  ([(8,173), (8,181), (8,245), (9,43), (9,45), (9,75), (9,173), (9,181), (10,45), (11,45),
    (12,79), (12,107), (12,115), (13,43), (13,79), (13,143)],
    0x30021000200211002002120020003002100020021100200212002),
  ([(9,163), (9,195), (11,231), (12,39), (12,71), (12,103), (12,231), (13,39), (13,71), (13,103),
    (13,135), (13,199), (14,103), (14,119)],
    0x10300c1100200b11002002120020003002100020021100200212002),
  ([(9,185)],
    0x30021000200c130020041200200a11002009100020021100200b100020021100200312112002110020011000200510002005100020041210200311002005120020003002100020021100200212002),
  ([(9,189)],
    0x10300c110020041000200711002005130020091000200c11002005120020003002100020021100200212002),
  ([(9,213), (9,229), (11,61), (12,83), (12,91), (41,197)],
    0x20300211002009110020021100200510003002100020021100200212002),
  ([(10,61)],
    0x1030021000200110002009110020021000200311002002120020003002100020021100200212002),
  ([(10,77)],
    0x3002100020011000200313112002110020011000200a110020041200200311002007100020103002100020021100200d10002002100020031311200b1),
  ([(10,157)],
    0x1030021000200110002005130020031100200b11002004110020021200200110103002100020021100200d10002002100020031311200b1),
  ([(11,93), (11,125)],
    0x20300b1000200513112002110020021100200510003002100020021100200212002),
  ([(12,51), (41,156), (41,204), (43,76)],
    0x10300c100020041210200311002005120020003002100020021100200212002),
  ([(12,59)],
    0x10300c100020041210200813112002110020021100200510003002100020021100200212002),
  ([(17,139), (25,75), (25,139), (25,214), (27,70), (27,210), (27,214), (29,70), (29,74), (29,75),
    (29,82), (29,98), (29,210)],
    0x10300c1000200c121120031020300d1100200d1000200e1311200b1),
  ([(17,142), (17,204), (18,92), (18,120), (19,28), (19,140), (25,204), (26,28), (26,92), (27,28),
    (27,82), (27,90), (27,92), (27,94), (27,140), (27,194), (27,204), (27,206)],
    0x3002100020021000200912002020300d1100200d1000200e131120031),
  ([(18,212), (26,212), (27,84), (29,68)],
    0x203002100020021100200212002020300d1100200d1000200e1311200b1),
  ([(19,148), (27,148)],
    0x10300c1000200c10002006121120031020300d1100200d1000200e1311200b1),
  ([(19,216)],
    0x10300c1100200b10002002100020091020300d1100200d1000200e131120071),
  ([(24,30), (24,51), (24,58), (26,222)],
    0x20300b1000200c1000200c12002020300d1100200d1100200d12002),
  ([(24,147), (24,155)],
    0x3002100020021100200312102008102030021100200211002009100020021100200212002),
  ([(26,73)],
    0x10300210002002110020011000200a100020011022300b12112002110020011111200c100020011000200d13002001130020071000200711112002111020021000200210002003131120071),
  ([(26,89)],
    0x10300c1100200b10002002100020091020300d1100200d1000200e131120031),
  ([(34,157)],
    0x303002100020021100200b11002004110020021200200110103002100020021100200d10002002100020031311200b1),
  ([(34,189)],
    0x2030021100200911102002100020051010300e110020041211200c1000200d10002003131120071)
]

private def remainingData : List ((Half × Half) × List Edit) := [
  ((5,139),
    [.markov (.fixed 4 [.cycle 7, .braid 1 1 3]),
     .markov (.fixed 4 [.cycle 14, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 1 1 2]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 2, .cancel 0 1]),
     .markov (.fixed 4 [.cycle 9, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 11, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 6]),
     .singleton 1,
     .markov (.fixed 3 [.cycle 12, .cancel 0 0])]),
  ((9,155),
    [.markov (.fixed 4 [.braid 0 0 2]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 1, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 12, .braid 1 1 1]),
     .markov (.fixed 4 [.cycle 1, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 1 1 2]),
     .markov (.fixed 4 [.cycle 12, .cancel 1 1]),
     .markov (.fixed 4 [.cycle 5, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 11, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 3]),
     .singleton 1,
     .markov (.fixed 3 [.cycle 12, .cancel 0 0])]),
  ((13,27),
    [.markov (.fixed 4 [.braid 0 0 2]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 1, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 12, .braid 1 1 1]),
     .markov (.fixed 4 [.cycle 12, .braid 1 1 2]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 2]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 0]),
     .markov (.exchange 4 11 false),
     .markov (.fixed 4 [.cycle 2, .braid 1 1 1]),
     .markov (.fixed 4 [.cycle 2, .braid 1 1 1]),
     .markov (.fixed 4 [.cycle 4, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 2, .cancel 0 1]),
     .markov (.fixed 4 [.cycle 7, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 12, .cancel 0 1])]),
  ((25,154),
    [.markov (.fixed 4 [.cycle 7, .braid 1 1 3]),
     .markov (.fixed 4 [.cycle 14, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 13, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 13, .cancel 0 2]),
     .markov (.fixed 4 [.cycle 3, .braid 1 1 2]),
     .markov (.fixed 4 [.cycle 3, .braid 0 0 1]),
     .markov (.exchange 8 12 true),
     .markov (.fixed 4 [.cycle 11, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 11, .braid 0 0 1]),
     .markov (.fixed 4 [.cycle 2, .braid 0 0 0]),
     .markov (.fixed 4 [.cycle 2, .cancel 0 1])])
]

private def nibble (code offset : Nat) : Nat := (code >>> (4*offset)) % 16

private def decodeFixed (code : Nat) : Option (BraidReduction.Edit 4) :=
  match nibble code 0 with
  | 1 => some (.cycle (nibble code 1))
  | 2 => some (.braid (nibble code 1) (nibble code 2) (nibble code 3))
  | 3 => some (.cancel (nibble code 1) (nibble code 2))
  | 4 => some (.exposeCycle (nibble code 1))
  | _ => none

private def unpackFixed : Nat → Nat → Option (List (BraidReduction.Edit 4))
  | 0, code => if code == 0 then some [] else none
  | fuel+1, code =>
    if code == 0 then some [] else do
      let first ← decodeFixed (code % 65536)
      let rest ← unpackFixed fuel (code >>> 16)
      return first :: rest

private def checkFixedGroup (entry : List (Half × Half) × Nat) : Bool :=
  (unpackFixed 64 entry.2).any fun moves => entry.1.all fun (u,v) =>
    checkTo (braid (ofHalves u v)) covered [.markov (.fixed 4 moves)]

set_option maxHeartbeats 4500000 in
private theorem fixed_checked : fixedData.all checkFixedGroup = true := by
  decide +kernel

private theorem remaining_checked : remainingData.all (fun ((u,v),moves) =>
    checkTo (braid (ofHalves u v)) covered moves) = true := by
  decide +kernel

/-- Pairs of half-word sign masks whose replay certificates have been checked. -/
def replayedHalves : List (Half × Half) := fixedData.flatMap Prod.fst ++ remainingData.map Prod.fst

theorem replayedHalves_length : replayedHalves.length = 383 := by decide +kernel

/-- Unit-Jones detection holds for every signing in the replay table. -/
theorem detects_of_replayed {u v : Half} (listed : (u,v) ∈ replayedHalves) : Detects (ofHalves u v) := by
  rcases List.mem_append.mp listed with fixed | remaining
  · obtain ⟨entry,member,inGroup⟩ := List.mem_flatMap.mp fixed
    have groupChecked := List.all_eq_true.mp fixed_checked entry member
    unfold checkFixedGroup at groupChecked
    cases decoded : unpackFixed 64 entry.2 with
    | none => simp [decoded] at groupChecked
    | some moves =>
      have allChecked := by simpa only [decoded,Option.any_some] using groupChecked
      exact detects_of_replay (List.all_eq_true.mp allChecked (u,v) inGroup)
  · obtain ⟨⟨⟨a,b⟩,moves⟩,member,equal⟩ := List.mem_map.mp remaining
    have checked := List.all_eq_true.mp remaining_checked _ member
    change (a,b) = (u,v) at equal
    cases equal
    exact detects_of_replay checked

/-- Every symmetry of a signing in the replay table satisfies detection. -/
theorem detects_of_replayed_orbit {m : Masks} {u v : Half} (listed : (u,v) ∈ replayedHalves)
    (inOrbit : m ∈ orbit (ofHalves u v)) : Detects m :=
  (detects_iff_of_orbit inOrbit).mpr (detects_of_replayed listed)

/-- The four sign pairs whose replays use a singleton collapse or exchange. -/
def cutOrExchangeHalves : List (Half × Half) := remainingData.map Prod.fst

private theorem closes_positive (i : Fin 42) : 0 < Strands5.model.closes i := by
  have allStates : ∀ j : Fin 42, 0 < Strands5.model.closes j := by decide +kernel
  exact allStates i

set_option maxHeartbeats 3000000 in
private theorem exact_cutOrExchange : cutOrExchangeHalves.all (fun (u,v) =>
    matchingPolynomial Strands5.model (word (ofHalves u v)) == [(0,1)]) = true := by
  decide +kernel

/-- The four representatives needing a singleton collapse or exchange are unknots. -/
theorem isUnknot_of_cutOrExchange {u v : Half} (listed : (u,v) ∈ cutOrExchangeHalves) :
    IsUnknot (braid (ofHalves u v)) := by
  have covered : (u,v) ∈ replayedHalves := List.mem_append_right _ listed
  have polynomial := beq_iff_eq.mp (List.all_eq_true.mp exact_cutOrExchange (u,v) listed)
  apply detects_of_replayed covered
  funext e
  change jonesCoefficient ⟨4,word (ofHalves u v)⟩ e = oneCoefficient e
  rw [← matchingPolynomial_correct Strands5.model Strands5.vertical closes_positive, polynomial]
  simp [SparseLaurent.coefficient, oneCoefficient]

end Jones.FiveStrandFourPass
