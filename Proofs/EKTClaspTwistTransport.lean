import Proofs.EKTClaspFirstCutReduction

/-! Move twist blocks through fixed clasp rows using certified Artin identities. -/

namespace Jones.EKT

open SparseLaurent

local infix:50 " ≈ₐ " => SignedArtin.Equivalent

private theorem crossingTransport (i j : Fin 3) (word : BraidWord 3)
    (h : ⟨i,.positive⟩ :: word ≈ₐ word ++ [⟨j,.positive⟩]) (s : Sign) :
    ⟨i,s⟩ :: word ≈ₐ word ++ [⟨j,s⟩] := by
  cases s with
  | positive => exact h
  | negative =>
    let ip : Crossing 3 := ⟨i,.positive⟩
    let im : Crossing 3 := ⟨i,.negative⟩
    let jp : Crossing 3 := ⟨j,.positive⟩
    let jm : Crossing 3 := ⟨j,.negative⟩
    change im :: word ≈ₐ word ++ [jm]
    have insert : (im :: word) ++ [jp,jm] ≈ₐ im :: word := by
      simpa only [List.append_nil,Sign.flip,jp,jm] using
        (SignedArtin.Equivalent.step (BraidStep.cancel j .positive)).context (im :: word) []
    have remove : [im,ip] ++ (word ++ [jm]) ≈ₐ word ++ [jm] := by
      simpa only [List.nil_append,Sign.flip,im,ip] using
        (SignedArtin.Equivalent.step (BraidStep.cancel i .negative)).context [] (word ++ [jm])
    calc
      _ ≈ₐ (im :: word) ++ [jp,jm] := insert.symm
      _ ≈ₐ [im,ip] ++ (word ++ [jm]) := by
        simpa only [List.nil_append,List.cons_append,List.append_assoc] using h.symm.context [im] [jm]
      _ ≈ₐ _ := remove

/-- An intertwining identity for the positive generator transports every
signed word at that gap. -/
theorem twistBlock_transport (i j : Fin 3) (word : BraidWord 3)
    (h : ⟨i,.positive⟩ :: word ≈ₐ word ++ [⟨j,.positive⟩]) (signs : List Sign) :
    twistBlock i signs ++ word ≈ₐ word ++ twistBlock j signs := by
  induction signs with
  | nil => simpa only [twistBlock,List.map_nil,List.nil_append,List.append_nil] using
      (SignedArtin.Equivalent.refl word)
  | cons s rest ih =>
    let x : Crossing 3 := ⟨i,s⟩
    let y : Crossing 3 := ⟨j,s⟩
    change x :: (twistBlock i rest ++ word) ≈ₐ word ++ y :: twistBlock j rest
    calc
      _ ≈ₐ x :: (word ++ twistBlock j rest) := by
        simpa only [List.append_nil,List.nil_append,List.cons_append] using ih.context [x] []
      _ ≈ₐ _ := by
        simpa only [List.nil_append,List.cons_append,List.append_assoc] using
          (crossingTransport i j word h s).context [] (twistBlock j rest)

/-- Check the Artin identity moving the generator at p to the generator at q. -/
def claspSiteTransportCheck (p q : ClaspSite) : Bool :=
  if p.1.val ≤ q.1.val then
    let word := claspSegment p.1 q.1
    SignedArtin.rightReverseWalkCheck (⟨p.2,.positive⟩ :: word) (word ++ [⟨q.2,.positive⟩]) 128
  else false

theorem claspSiteTransportCheck_sound {p q : ClaspSite} (h : claspSiteTransportCheck p q = true)
    (signs : List Sign) :
    twistBlock p.2 signs ++ claspSegment p.1 q.1 ≈ₐ claspSegment p.1 q.1 ++ twistBlock q.2 signs := by
  unfold claspSiteTransportCheck at h
  split at h
  · exact twistBlock_transport _ _ _ (SignedArtin.rightReverseWalkCheck_sound h) signs
  · contradiction

private theorem claspPrefix_append_segment (p q : ClaspCut) (ordered : p.val ≤ q.val) :
    claspWord.take p.val ++ claspSegment p q = claspWord.take q.val := by
  unfold claspSegment
  rw [← List.take_add, Nat.add_sub_of_le ordered]

private theorem claspSegments_append (p q r : ClaspCut) (pq : p.val ≤ q.val) (qr : q.val ≤ r.val) :
    claspSegment p q ++ claspSegment q r = claspSegment p r := by
  have length : (q.val-p.val) + (r.val-q.val) = r.val-p.val := by omega
  simpa only [claspSegment, List.drop_drop, Nat.add_sub_of_le pq, length] using
    (List.take_add (l := claspWord.drop p.val) (i := q.val-p.val) (j := r.val-q.val)).symm

private theorem twistBlock_append (i : Fin 3) (first last : List Sign) :
    twistBlock i (first ++ last) = twistBlock i first ++ twistBlock i last :=
  List.map_append

private theorem claspInsertTwistPair_eq (p q : ClaspSite) (left right : List Sign) :
    claspInsertTwistPair p q left right = claspWord.take p.1.val ++
      (twistBlock p.2 left ++ (claspSegment p.1 q.1 ++ (twistBlock q.2 right ++ claspWord.drop q.1.val))) :=
  rfl

/-- Exclude unit Jones when the first two blocks can be joined by transport. -/
theorem clasp_transport_first_two_nonunit (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val) (transport : claspSiteTransportCheck p q = true)
    (left middle right : List Sign) (writhe : Int) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  apply clasp_nonunit_of_equivalent_pair p q r q r qr left middle right (left ++ middle) right writhe
  have move := (claspSiteTransportCheck_sound transport left).context (claspWord.take p.1.val)
    (twistBlock q.2 middle ++ (claspSegment q.1 r.1 ++ (twistBlock r.2 right ++ claspWord.drop r.1.val)))
  simpa only [claspAtSites, TripleTwistClasp.word, claspInsertTwistPair_eq,
    ← claspPrefix_append_segment p.1 q.1 pq, twistBlock_append, List.append_assoc] using move

/-- Exclude unit Jones when the last two blocks can be joined by transport. -/
theorem clasp_transport_last_two_nonunit (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val) (transport : claspSiteTransportCheck q r = true)
    (left middle right : List Sign) (writhe : Int) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  apply clasp_nonunit_of_equivalent_pair p q r p r (Nat.le_trans pq qr) left middle right left (middle ++ right) writhe
  have move := (claspSiteTransportCheck_sound transport middle).context
    (claspWord.take p.1.val ++ (twistBlock p.2 left ++ claspSegment p.1 q.1))
    (twistBlock r.2 right ++ claspWord.drop r.1.val)
  simpa only [claspAtSites, TripleTwistClasp.word, claspInsertTwistPair_eq,
    ← claspSegments_append p.1 q.1 r.1 pq qr, twistBlock_append, List.append_assoc] using move

/-- Transport the first block across both fixed intervals and commute it
past the middle block where their strand pairs are disjoint. -/
theorem clasp_transport_outer_two_nonunit (p q r : ClaspSite) (gap : Fin 3)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (first : claspSiteTransportCheck p (q.1,gap) = true)
    (last : claspSiteTransportCheck (q.1,gap) r = true)
    (apart : gap.val + 1 < q.2.val ∨ q.2.val + 1 < gap.val)
    (left middle right : List Sign) (writhe : Int) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  apply clasp_nonunit_of_equivalent_pair p q r q r qr left middle right middle (left ++ right) writhe
  let front := claspWord.take p.1.val
  let beforeMiddle := claspSegment p.1 q.1
  let beforeLast := claspSegment q.1 r.1
  let middleBlock := twistBlock q.2 middle
  let firstBlock := twistBlock p.2 left
  let transportedBlock := twistBlock gap left
  let lastGapBlock := twistBlock r.2 left
  let suffix := twistBlock r.2 right ++ claspWord.drop r.1.val
  have moved : front ++ (firstBlock ++ (beforeMiddle ++ (middleBlock ++ (beforeLast ++ suffix)))) ≈ₐ front ++ (beforeMiddle ++ (middleBlock ++ (beforeLast ++ (lastGapBlock ++ suffix)))) := by
    calc
      _ ≈ₐ front ++ (beforeMiddle ++ (transportedBlock ++ (middleBlock ++ (beforeLast ++ suffix)))) := by
        simpa only [firstBlock,transportedBlock,beforeMiddle,List.append_assoc] using
          (claspSiteTransportCheck_sound first left).context front (middleBlock ++ (beforeLast ++ suffix))
      _ ≈ₐ front ++ (beforeMiddle ++ (middleBlock ++ (transportedBlock ++ (beforeLast ++ suffix)))) := by
        simpa only [transportedBlock,middleBlock,List.append_assoc] using
          (twistBlocks_commute gap q.2 left middle apart).context (front ++ beforeMiddle) (beforeLast ++ suffix)
      _ ≈ₐ _ := by
        simpa only [transportedBlock,lastGapBlock,beforeLast,List.append_assoc] using
          (claspSiteTransportCheck_sound last left).context (front ++ (beforeMiddle ++ middleBlock)) suffix
  simpa only [claspAtSites, TripleTwistClasp.word, claspInsertTwistPair_eq,
    ← claspPrefix_append_segment p.1 q.1 pq, twistBlock_append, List.append_assoc,
    front,beforeMiddle,beforeLast,middleBlock,firstBlock,lastGapBlock,suffix] using moved

/-- Look for an adjacent pair to combine, or a gap at the middle cut
through which the first block can pass the middle block. -/
def claspSiteTripleCombines (p q r : ClaspSite) : Bool :=
  claspSiteTransportCheck p q || claspSiteTransportCheck q r ||
    (List.finRange 3).any (fun gap =>
      claspSiteTransportCheck p (q.1,gap) &&
        decide (gap.val + 1 < q.2.val ∨ q.2.val + 1 < gap.val) &&
        claspSiteTransportCheck (q.1,gap) r)

theorem claspSiteTripleCombines_nonunit (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val) (checked : claspSiteTripleCombines p q r = true)
    (left middle right : List Sign) (writhe : Int) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  simp only [claspSiteTripleCombines, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc] at checked
  rcases checked with first | last | ⟨gap,_,⟨first,apart⟩,last⟩
  · exact clasp_transport_first_two_nonunit p q r pq qr first left middle right writhe
  · exact clasp_transport_last_two_nonunit p q r pq qr last left middle right writhe
  · exact clasp_transport_outer_two_nonunit p q r gap pq qr first last apart left middle right writhe

private theorem claspSegment_first (cut : ClaspCut) : claspSegment 0 cut = claspWord.take cut.val := by
  simp [claspSegment]

/-- If all three sites are transported from the first cut, the whole
three-block word is Artin equivalent to the corresponding first-cut word. -/
theorem claspAtSites_artin_firstCut (p q r : ClaspSite) (i j k : Fin 3)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (hp : claspSiteTransportCheck (0,i) p = true)
    (hq : claspSiteTransportCheck (0,j) q = true)
    (hr : claspSiteTransportCheck (0,k) r = true)
    (left middle right : List Sign) :
    (firstCutClasp (i,j,k)).word left middle right ≈ₐ (claspAtSites p q r).word left middle right := by
  let first := twistBlock i left
  let second := twistBlock j middle
  let third := twistBlock k right
  let last := twistBlock r.2 right ++ claspWord.drop r.1.val
  let afterMiddle := claspSegment q.1 r.1 ++ last
  let afterFirst := claspSegment p.1 q.1 ++ (twistBlock q.2 middle ++ afterMiddle)
  change first ++ (second ++ (third ++ claspWord)) ≈ₐ
    claspWord.take p.1.val ++ (twistBlock p.2 left ++ afterFirst)
  calc
    _ ≈ₐ first ++ (second ++ (claspWord.take r.1.val ++ last)) := by
      simpa only [claspSegment_first, List.append_assoc, List.take_append_drop, third, last] using
        (claspSiteTransportCheck_sound hr right).context (first ++ second) (claspWord.drop r.1.val)
    _ ≈ₐ first ++ (claspWord.take q.1.val ++ (twistBlock q.2 middle ++ afterMiddle)) := by
      rw [← claspPrefix_append_segment q.1 r.1 qr]
      simpa only [claspSegment_first, List.append_assoc, second, afterMiddle] using
        (claspSiteTransportCheck_sound hq middle).context first afterMiddle
    _ ≈ₐ _ := by
      rw [← claspPrefix_append_segment p.1 q.1 pq]
      simpa only [claspSegment_first, List.nil_append, List.append_assoc, first, afterFirst] using
        (claspSiteTransportCheck_sound hp left).context [] afterFirst

/-- A successful first-cut solver result classifies the same net twist
triples at any three sites transported from that first-cut order. -/
theorem claspAtSites_unit_iff_mem_firstCut (p q r : ClaspSite) (i j k : Fin 3)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (hp : claspSiteTransportCheck (0,i) p = true)
    (hq : claspSiteTransportCheck (0,j) q = true)
    (hr : claspSiteTransportCheck (0,k) r = true)
    (top : ClaspDirections) (left middle right : List Sign) (points : List (Int × Int × Int))
    (bottomFits : claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2)
    (found : (firstCutClasp (i,j,k)).orientedUnitTriples? top = some points) :
    orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  have move := claspAtSites_artin_firstCut p q r i j k pq qr hp hq hr left middle right
  rw [← orientedClaspJones_eq_of_artin move top]
  apply (firstCutClasp (i,j,k)).oriented_unit_iff_mem_unitTriples rfl rfl top left middle right points _ found
  rw [orientClaspWord_eq_of_artin move top]
  exact bottomFits

end Jones.EKT
