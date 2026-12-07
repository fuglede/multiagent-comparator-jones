import Proofs.EKTClaspIntegerEvaluation
import Proofs.EKTClaspTwoSites

/-!
# Exact profiles of ordered clasp site pairs

Polarize the evaluation using the original clasp and the two positive
singleton insertions. The integer transfer gives all four channel
coefficients with a common denominator.
-/

namespace Jones.EKT

open Lean.Grind RationalBilinear

abbrev ClaspSite := ClaspCut × Fin 3

private def middle (p q : ClaspSite) : BraidWord 3 :=
  (claspWord.drop p.1.val).take (q.1.val-p.1.val)

/-- The profile of the ordered pair of clasp sites. -/
def claspSitePairProfile (p q : ClaspSite) : Coefficients :=
  claspTwistProfile (claspWord.take p.1.val) p.2 (middle p q) q.2 (claspWord.drop q.1.val)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)

private def positiveClasp : List (Fin 3) := claspWord.map Crossing.index

private def singlePositive (p : ClaspSite) : List (Fin 3) :=
  positiveClasp.take p.1.val ++ p.2 :: positiveClasp.drop p.1.val

private def doublePositive (p q : ClaspSite) : List (Fin 3) :=
  positiveClasp.take p.1.val ++ [p.2] ++ (positiveClasp.drop p.1.val).take (q.1.val-p.1.val) ++
    q.2 :: positiveClasp.drop q.1.val

private def scale : Int := (2 : Int)^66

private def capScaled (p : ClaspSite) : Int := 16*scaledClaspAtTwo (singlePositive p)+17*scale

private def doubleCapScaled (p q : ClaspSite) : Int :=
  4*scaledClaspAtTwo (doublePositive p q)+68*scale-4*capScaled p-4*capScaled q

private abbrev IntegerProfile := Int × Int × Int × Int

private def integerProfile (p q : ClaspSite) : IntegerProfile :=
  let l := capScaled p
  let r := capScaled q
  let b := doubleCapScaled p q
  (-4913*scale+272*(l+r)+64*b, -272*l-64*b, -272*r-64*b, 64*b)

private def decodeProfile (profile : IntegerProfile) : Coefficients :=
  let inverse := (1 : Rat)/(1156*(scale : Rat))
  ⟨inverse*(profile.1 : Rat),inverse*(profile.2.1 : Rat),
    inverse*(profile.2.2.1 : Rat),inverse*(profile.2.2.2 : Rat)⟩

private def boxValue (word : BraidWord 3) : Rat :=
  claspEvaluation 2 word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)

private def capValue (p : ClaspSite) : Rat :=
  claspCapEvaluation 2 (claspWord.take p.1.val) p.2 (claspWord.drop p.1.val)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)

private def doubleCapValue (p q : ClaspSite) : Rat :=
  claspDoubleCapEvaluation 2 (claspWord.take p.1.val) p.2 (middle p q) q.2 (claspWord.drop q.1.val)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)

private theorem baseValue : boxValue claspWord = (-17/4 : Rat) := by decide +kernel

private theorem capScaled_correct (p : ClaspSite) : (capScaled p : Rat) = scale*capValue p := by
  have layout : ∀ (c : ClaspCut) (i : Fin 3), (singlePositive (c,i)).length = 9 ∧
      (singlePositive (c,i)).map (fun i => (⟨i,.positive⟩ : Crossing 3)) = claspTwistInsertion c i [.positive] := by
    decide +kernel
  have gold := scaledClaspAtTwo_correct (singlePositive p)
  rw [(layout p.1 p.2).1, (layout p.1 p.2).2] at gold
  change (scaledClaspAtTwo (singlePositive p) : Rat) = (2 : Rat)^36*(8 : Rat)^9*
    boxValue (claspTwistInsertion p.1 p.2 [.positive]) at gold
  have factor : (16 : Rat)*((2 : Rat)^36*(8 : Rat)^9) = 2*(scale : Rat) := by decide +kernel
  have one := claspEvaluation_twist 2 (claspWord.take p.1.val) p.2 [.positive] (claspWord.drop p.1.val)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  rw [List.take_append_drop, show TwoPassTrace.loopValue 2 = (-17/4 : Rat) by decide +kernel,
    show throughTwistWeight 2 [.positive] = 2 by decide +kernel,
    show turnbackTwistWeight 2 [.positive] = (-1/8 : Rat) by decide +kernel] at one
  change (-17/4 : Rat)*boxValue (claspTwistInsertion p.1 p.2 [.positive]) =
    2*((-17/4 : Rat)*boxValue claspWord-capValue p) + (-1/8 : Rat)*capValue p at one
  rw [baseValue] at one
  simp only [capScaled, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, gold]
  grind

private theorem split_clasp (p q : ClaspSite) (order : p.1.val ≤ q.1.val) :
    middle p q ++ claspWord.drop q.1.val = claspWord.drop p.1.val ∧
    claspWord.take p.1.val ++ middle p q = claspWord.take q.1.val := by
  have cuts : ∀ (c d : ClaspCut), c.val ≤ d.val →
      middle (c,0) (d,0) ++ claspWord.drop d.val = claspWord.drop c.val ∧
      claspWord.take c.val ++ middle (c,0) (d,0) = claspWord.take d.val := by decide +kernel
  exact cuts p.1 q.1 order

private theorem doubleCapScaled_correct (p q : ClaspSite) (order : p.1.val ≤ q.1.val) :
    (doubleCapScaled p q : Rat) = scale*doubleCapValue p q := by
  have layout : ∀ (c d : ClaspCut) (i j : Fin 3), c.val ≤ d.val →
      (doublePositive (c,i) (d,j)).length = 10 ∧
      (doublePositive (c,i) (d,j)).map (fun i => (⟨i,.positive⟩ : Crossing 3)) =
        claspWord.take c.val ++ (twistBlock i [.positive] ++
          (middle (c,i) (d,j) ++ (twistBlock j [.positive] ++ claspWord.drop d.val))) := by
    decide +kernel
  have ⟨length,word⟩ := layout p.1 q.1 p.2 q.2 order
  have gold := scaledClaspAtTwo_correct (doublePositive p q)
  rw [length, word] at gold
  let w := claspWord.take p.1.val ++ (twistBlock p.2 [.positive] ++
      (middle p q ++ (twistBlock q.2 [.positive] ++ claspWord.drop q.1.val)))
  have factor : (2 : Rat)^36*(8 : Rat)^10 = (scale : Rat) := by decide +kernel
  change (scaledClaspAtTwo (doublePositive p q) : Rat) = (2 : Rat)^36*(8 : Rat)^10*boxValue w at gold
  rw [factor] at gold
  have expansion := claspEvaluation_twoTwists 2 (by decide +kernel) (claspWord.take p.1.val) p.2 [.positive]
    (middle p q) q.2 [.positive] (claspWord.drop q.1.val) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  obtain ⟨right,left⟩ := split_clasp p q order
  rw [right, left, List.take_append_drop, show throughTwistWeight 2 [.positive] = 2 by decide +kernel,
    show twistCapWeight 2 [.positive] = (1/2 : Rat) by decide +kernel] at expansion
  change boxValue w = (2 : Rat)*2*boxValue claspWord + (1/2 : Rat)*2*capValue p +
    (2 : Rat)*(1/2 : Rat)*capValue q + (1/2 : Rat)*(1/2 : Rat)*doubleCapValue p q at expansion
  rw [baseValue] at expansion
  simp only [doubleCapScaled, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat,
    gold, capScaled_correct]
  grind

private theorem decodeProfile_correct (p q : ClaspSite) (order : p.1.val ≤ q.1.val) :
    decodeProfile (integerProfile p q) = claspSitePairProfile p q := by
  have ⟨right,left⟩ := split_clasp p q order
  unfold claspSitePairProfile claspTwistProfile
  rw [right,left,List.take_append_drop]
  let c := capValue p
  let d := capValue q
  let b := doubleCapValue p q
  have inverse : ((1 : Rat)/(1156*(scale : Rat)))*(scale : Rat) = (1/1156 : Rat) := by decide +kernel
  simp only [decodeProfile, integerProfile, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul,
    Rat.intCast_ofNat, Rat.intCast_neg, capScaled_correct, doubleCapScaled_correct p q order]
  change _ = (⟨boxValue claspWord - (-4/17 : Rat)*c - (-4/17 : Rat)*d + (16/289 : Rat)*b,
    (-4/17 : Rat)*c - (16/289 : Rat)*b, (-4/17 : Rat)*d - (16/289 : Rat)*b, (16/289 : Rat)*b⟩ : Coefficients)
  rw [baseValue]
  congr 1 <;> grind

/-- Compute the pair profile from short positive integer transfers. -/
def computedClaspSitePairProfile (p q : ClaspSite) : Coefficients :=
  decodeProfile (integerProfile p q)

theorem computedClaspSitePairProfile_correct (p q : ClaspSite) (order : p.1.val ≤ q.1.val) :
    computedClaspSitePairProfile p q = claspSitePairProfile p q := decodeProfile_correct p q order

private def sites : List ClaspSite := (List.finRange 9).flatMap fun c => (List.finRange 3).map (c, ·)

private def orderedPairs : List (ClaspSite × ClaspSite) := sites.flatMap fun p =>
  (sites.filter fun q => p.1.val ≤ q.1.val).map (p, ·)

theorem orderedClaspSitePairs_count : orderedPairs.length = 405 := by decide +kernel

/-- One representative of each profile, with cuts and gaps numbered from zero. -/
def claspPairRepresentatives : List (ClaspSite × ClaspSite) := [
  ((0,0),(0,0)), ((0,0),(0,1)), ((0,0),(0,2)), ((0,1),(0,0)), ((0,1),(0,1)),
  ((0,1),(0,2)), ((0,1),(1,0)), ((0,1),(1,2)), ((0,1),(3,1)), ((0,1),(5,0)),
  ((0,1),(5,2)), ((0,1),(7,1)), ((0,2),(0,0)), ((0,2),(0,1)), ((0,2),(0,2)),
  ((1,0),(1,1)), ((1,0),(1,2)), ((1,0),(5,0)), ((1,2),(1,1)), ((1,2),(5,2))]

theorem claspPairRepresentatives_count : claspPairRepresentatives.length = 20 := rfl

theorem claspPairRepresentatives_order :
    ∀ repr ∈ claspPairRepresentatives, repr.1.1.val ≤ repr.2.1.val := by decide +kernel

private def representativeIntegers : List IntegerProfile :=
  claspPairRepresentatives.map fun (p,q) => integerProfile p q

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem classify_orderedPairs :
    let known := representativeIntegers
    orderedPairs.all (fun (p,q) => known.contains (integerProfile p q)) = true := by decide +kernel

private theorem mem_sites (p : ClaspSite) : p ∈ sites := by
  exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange p.1,List.mem_map_of_mem (List.mem_finRange p.2)⟩

/-- Every ordered choice of two clasp sites has one of the twenty profiles. -/
theorem claspSitePairProfile_represented (p q : ClaspSite) (order : p.1.val ≤ q.1.val) :
    ∃ repr ∈ claspPairRepresentatives, claspSitePairProfile p q = claspSitePairProfile repr.1 repr.2 := by
  have present : (p,q) ∈ orderedPairs := List.mem_flatMap.mpr
    ⟨p, mem_sites p, List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_sites q, decide_eq_true order⟩)⟩
  have known := List.all_eq_true.mp classify_orderedPairs (p,q) present
  obtain ⟨repr,hrepr,equal⟩ := List.mem_map.mp (List.contains_iff_mem.mp known)
  exact ⟨repr,hrepr,by rw [← decodeProfile_correct p q order,
    ← decodeProfile_correct repr.1 repr.2 (claspPairRepresentatives_order repr hrepr), ← equal]⟩

end Jones.EKT
