import Proofs.EKTClaspPairProfiles

/-!
# Exclusion for all pairs of EKT clasp sites

The ordered site pairs reduce to twenty profiles. The diagonal
profiles use the combined exponent. For the other profiles the
dyadic search subdivides the ratio ranges until each rectangle avoids
the signed powers of two.
-/

namespace Jones.EKT

open SparseLaurent

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
private theorem check_representative_profiles :
    claspPairRepresentatives.all (fun (p,q) => checkTwistProfile (computedClaspSitePairProfile p q) 18) = true := by
  decide +kernel

theorem claspSitePairProfile_excludesUnit (p q : ClaspSite) (order : p.1.val ≤ q.1.val) :
    ProfileExcludesUnit (claspSitePairProfile p q) := by
  obtain ⟨⟨u,v⟩,member,equal⟩ := claspSitePairProfile_represented p q order
  rw [equal, ← computedClaspSitePairProfile_correct u v (claspPairRepresentatives_order (u,v) member)]
  exact checkTwistProfile_sound _ 18 (List.all_eq_true.mp check_representative_profiles (u,v) member)

/-- Insert one twist block at each of two clasp sites, in the indicated order. -/
def claspInsertTwistPair (p q : ClaspSite) (left right : List Sign) : BraidWord 3 :=
  let middle := (claspWord.drop p.1.val).take (q.1.val-p.1.val)
  claspWord.take p.1.val ++ (twistBlock p.2 left ++
    (middle ++ (twistBlock q.2 right ++ claspWord.drop q.1.val)))

/-- With the two tangle boxes fixed, two twist blocks at any ordered
sites of the EKT clasp have nonunit Jones under every writhe normalization. -/
theorem clasp_two_site_twists_nonunit (p q : ClaspSite) (order : p.1.val ≤ q.1.val)
    (left right : List Sign) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor (claspInsertTwistPair p q left right)
      tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) (-3*writhe) (Khovanov.paritySign writhe)) ≠
      oneCoefficient :=
  clasp_twoTwists_nonunit_of_profile (claspWord.take p.1.val) p.2 left
    ((claspWord.drop p.1.val).take (q.1.val-p.1.val)) q.2 right (claspWord.drop q.1.val)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) (claspSitePairProfile_excludesUnit p q order) writhe

end Jones.EKT
