import Proofs.EKTClaspFirstCut
import Proofs.EKTClaspTwoSiteExclusion

/-!
Three-block reductions at repeated EKT sites and coverage of the first cut.
-/

namespace Jones.EKT

open SparseLaurent

local infix:50 " ≈ₐ " => SignedArtin.Equivalent

def firstCutAdjacentRepeatOrders : List ClaspGapOrder :=
  [(0,1,0),(1,0,1),(1,2,1),(2,1,2)]

abbrev firstCutBlocksCombine (i j k : Fin 3) : Prop :=
  i = j ∨ j = k ∨ (i = k ∧ (i.val + 1 < j.val ∨ j.val + 1 < i.val))

/-- The two solver lists and the repeated-gap obstruction cover every gap order. -/
theorem firstCut_gapOrder_cases :
    ∀ i j k : Fin 3,
      (i,j,k) ∈ firstCutGapOrders ∨ (i,j,k) ∈ firstCutAdjacentRepeatOrders ∨ firstCutBlocksCombine i j k := by
  have check : ∀ i j k : Fin 3,
      (firstCutGapOrders.contains (i,j,k) || firstCutAdjacentRepeatOrders.contains (i,j,k) ||
        decide (firstCutBlocksCombine i j k)) = true := by decide +kernel
  intro i j k
  simpa only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, or_assoc] using check i j k

private theorem twistBlock_append (i : Fin 3) (left right : List Sign) :
    twistBlock i (left ++ right) = twistBlock i left ++ twistBlock i right :=
  List.map_append

private theorem crossing_commutes_twistBlock (i j : Fin 3) (s : Sign) (right : List Sign)
    (apart : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    SignedArtin.Equivalent (⟨i,s⟩ :: twistBlock j right) (twistBlock j right ++ [⟨i,s⟩]) := by
  induction right with
  | nil => exact .refl _
  | cons t right ih =>
    let x : Crossing 3 := ⟨i,s⟩
    let y : Crossing 3 := ⟨j,t⟩
    change SignedArtin.Equivalent (x :: y :: twistBlock j right)
      (y :: (twistBlock j right ++ [x]))
    calc
      _ ≈ₐ y :: x :: twistBlock j right := by
        simpa only [List.nil_append,List.cons_append] using
          (SignedArtin.commute_signed i j s t apart).context [] (twistBlock j right)
      _ ≈ₐ _ := by
        simpa only [List.append_nil,List.nil_append,List.cons_append] using ih.context [y] []

/-- Arbitrary signed blocks on disjoint strand pairs commute by Artin moves. -/
theorem twistBlocks_commute (i j : Fin 3) (left right : List Sign)
    (apart : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    SignedArtin.Equivalent (twistBlock i left ++ twistBlock j right) (twistBlock j right ++ twistBlock i left) := by
  induction left with
  | nil => simpa [twistBlock] using SignedArtin.Equivalent.refl (twistBlock j right)
  | cons s left ih =>
    let x : Crossing 3 := ⟨i,s⟩
    let u := twistBlock i left
    let v := twistBlock j right
    change SignedArtin.Equivalent (x :: (u ++ v)) (v ++ x :: u)
    calc
      _ ≈ₐ x :: (v ++ u) := by
        simpa only [List.append_nil,List.nil_append,List.cons_append] using ih.context [x] []
      _ ≈ₐ _ := by
        simpa only [List.nil_append,List.cons_append,List.append_assoc,u,v] using
          (crossing_commutes_twistBlock i j s right apart).context [] u

/-- The clasp rows from cut p up to cut q. -/
def claspSegment (p q : ClaspCut) : BraidWord 3 :=
  (claspWord.drop p.val).take (q.val - p.val)

/-- Insert three blocks at ordered cuts of the EKT clasp. -/
def claspAtSites (p q r : ClaspSite) : TripleTwistClasp where
  front := claspWord.take p.1.val
  between := claspSegment p.1 q.1
  following := claspSegment q.1 r.1
  tail := claspWord.drop r.1.val
  firstGap := p.2
  secondGap := q.2
  thirdGap := r.2
  leftBox := tangleFiveOneTwo
  rightBox := mirrorBracket tangleFiveOneTwo

theorem clasp_nonunit_of_equivalent_pair (p q r u v : ClaspSite) (ordered : u.1.val ≤ v.1.val)
    (left middle right first last : List Sign) (writhe : Int)
    (h : SignedArtin.Equivalent ((claspAtSites p q r).word left middle right)
      (claspInsertTwistPair u v first last)) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  have bracket := claspBracketFor_eq_of_artin h tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  intro unit
  apply clasp_two_site_twists_nonunit u v ordered first last writhe
  funext e
  have atExponent := congrFun unit e
  change coefficient (addShift [] (claspBracketFor ((claspAtSites p q r).word left middle right)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) (-3*writhe) (Khovanov.paritySign writhe)) e =
    oneCoefficient e at atExponent
  simpa only [coefficient_addShift, bracket] using atExponent

/-- Two blocks at a repeated site combine when consecutive or separated only
by a block on disjoint strands at the same cut. The resulting clasp has
nonunit Jones under every writhe normalization. -/
theorem clasp_repeated_site_nonunit (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (writhe : Int)
    (repeated : p = q ∨ q = r ∨ (p = r ∧ (p.2.val + 1 < q.2.val ∨ q.2.val + 1 < p.2.val))) :
    coefficient ((claspAtSites p q r).normalized left middle right writhe) ≠ oneCoefficient := by
  rcases repeated with rfl | rfl | ⟨rfl,apart⟩
  · apply clasp_nonunit_of_equivalent_pair p p r p r qr left middle right (left ++ middle) right writhe
    simp only [claspAtSites, claspSegment, TripleTwistClasp.word, claspInsertTwistPair, Nat.sub_self, List.take_zero,
      List.nil_append, twistBlock_append, List.append_assoc]
    exact .refl _
  · apply clasp_nonunit_of_equivalent_pair p q q p q pq left middle right left (middle ++ right) writhe
    simp only [claspAtSites, claspSegment, TripleTwistClasp.word, claspInsertTwistPair, Nat.sub_self, List.take_zero,
      List.nil_append, twistBlock_append, List.append_assoc]
    exact .refl _
  · obtain ⟨cut,i⟩ := p
    obtain ⟨other,j⟩ := q
    have same : other = cut := Fin.ext (Nat.le_antisymm qr pq)
    subst other
    apply clasp_nonunit_of_equivalent_pair (cut,i) (cut,j) (cut,i) (cut,i) (cut,j) pq
      left middle right (left ++ right) middle writhe
    simp only [claspAtSites, claspSegment, TripleTwistClasp.word, claspInsertTwistPair, Nat.sub_self, List.take_zero,
      List.nil_append, twistBlock_append, List.append_assoc]
    have commute := twistBlocks_commute j i middle right apart.symm
    simpa only [List.append_assoc] using
      commute.context (claspWord.take cut.val ++ twistBlock i left) (claspWord.drop cut.val)

theorem firstCut_repeated_gap_nonunit (i j k : Fin 3) (left middle right : List Sign) (writhe : Int)
    (repeated : firstCutBlocksCombine i j k) :
    coefficient ((firstCutClasp (i,j,k)).normalized left middle right writhe) ≠ oneCoefficient := by
  apply clasp_repeated_site_nonunit (0,i) (0,j) (0,k) (Nat.le_refl _) (Nat.le_refl _) left middle right writhe
  simpa only [Prod.mk.injEq, true_and] using repeated

end Jones.EKT
