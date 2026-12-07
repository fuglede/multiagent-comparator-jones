import Proofs.KhovanovRankFiveFiltrationComparison
import Proofs.KhovanovRationalMirrorFiltration
import Proofs.KhovanovRationalMirrorUnreduced
import Proofs.KhovanovMirrorHomology
import Proofs.ThreeStrandDetection
import Proofs.BarNatanPackedBoundaryTest

/-! A rank-five width-four scalar discrepancy can be oriented so
that the upper integral cut supplies the torsion witness. -/

namespace Jones.Khovanov.RationalBarNatan

open MirrorCube
open Reduction (homologyDegrees canonicalClassAbove positiveAmbiguousWidthFourTable negativeAmbiguousWidthFourTable)

private theorem mirror_unitJones (b : Braid) (unit : jonesCoefficient b = oneCoefficient) :
    jonesCoefficient (mirror b) = oneCoefficient := by
  funext e
  have reflected : jonesCoefficient (mirror b) e = jonesCoefficient b (-e) :=
    ThreeStrand.jonesCoefficient_mirror b.word e
  rw [reflected,unit]
  simp [oneCoefficient]

private theorem binary_threshold_unique (A : Int → Prop) (q r : Int)
    (levelQ : ∀ p, A p ↔ p ≤ q) (levelR : ∀ p, A p ↔ p ≤ r) : q = r := by
  apply Int.le_antisymm
  · exact (levelR q).mp ((levelQ q).mpr (Int.le_refl q))
  · exact (levelQ r).mp ((levelR r).mpr (Int.le_refl r))

/-- If the width-four levels disagree, one orientation has binary
level two, rational level zero, and order-two torsion in the upper
cut at quantum degree two. The ordinary degree table is the positive
exceptional table, and there is a positive-filtration counterexample certificate. -/
theorem rank_five_width_four_mirror_positive_discrepancy_table (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (disagree : ¬ ∀ p, canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) :
    ∃ (c : Braid) (knotC : IsKnot c),
      (c = b ∨ c = mirror b) ∧ jonesCoefficient c = oneCoefficient ∧
      rationalCanonicalLevel c knotC = 0 ∧
      (∀ p, canonicalClassAbove c p ↔ p ≤ 2) ∧
      (homologyDegrees c).Perm positiveAmbiguousWidthFourTable ∧
      UpperCutOrderTwo c 2 ∧ ∃ indices, Reduction.checkDegreeBlockBoundary c 1 indices = true := by
  obtain ⟨r,threshold,shape⟩ :=
    rank_five_width_four_filtration_agreement_or_rational_zero b knot unit rank ten lo bounds
  rcases shape with same | ⟨qZero,cases⟩
  · exact (disagree (fun p => (threshold p).trans (same ▸ (rationalCanonicalClassAbove_iff b knot p).symm))).elim
  · have witness (c : Braid) (knotC : IsKnot c)
        (q0 : rationalCanonicalLevel c knotC = 0)
        (modTwo : ∀ p, canonicalClassAbove c p ↔ p ≤ 2) :
        UpperCutOrderTwo c 2 ∧ ∃ indices, Reduction.checkDegreeBlockBoundary c 1 indices = true := by
      refine ⟨?_, (Reduction.exists_degreeBlockBoundary_iff c knotC 1).mpr ((modTwo 1).mpr (by decide))⟩
      apply upper_order_two_of_modTwo_above_rational c knotC 2 ((modTwo 2).mpr (by decide))
      intro high
      have impossible := (rationalCanonicalClassAbove_iff c knotC 2).mp high
      rw [q0] at impossible
      omega
    rcases cases with ⟨pos,table⟩ | ⟨neg,table⟩
    · have modTwo (p : Int) : canonicalClassAbove b p ↔ p ≤ 2 := pos ▸ threshold p
      exact ⟨b,knot,Or.inl rfl,unit,qZero,modTwo,table,witness b knot qZero modTwo⟩
    · let c := mirror b
      let knotC : IsKnot c := (mirror_knot b).mpr knot
      obtain ⟨r',before,after⟩ := canonical_mirror_filtration b knot
      have same := binary_threshold_unique (canonicalClassAbove b) _ _ before threshold
      have modTwo (p : Int) : canonicalClassAbove c p ↔ p ≤ 2 := by
        have h := after p
        rw [same,neg] at h
        exact h
      have q0 : rationalCanonicalLevel c knotC = 0 := by
        change rationalCanonicalLevel (mirror b) ((mirror_knot b).mpr knot) = 0
        rw [rationalCanonicalLevel_mirror b knot,show rationalCanonicalLevel b knot = 0 from qZero,Int.neg_zero]
      have positive := (ordinaryMirror_width_four_table c).mpr (by
        change (homologyDegrees (mirror (mirror b))).Perm negativeAmbiguousWidthFourTable
        rwa [mirror_twice])
      exact ⟨c,knotC,Or.inr rfl,mirror_unitJones b unit,q0,modTwo,positive,witness c knotC q0 modTwo⟩

/-- A discrepancy is equivalent to a positive orientation with
the exact degree table, unreduced rational rank ten, and a packed
positive-filtration certificate. -/
theorem rank_five_width_four_discrepancy_iff_positive_orientation (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4) :
    (¬ ∀ p, canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) ↔
      ∃ (c : Braid) (knotC : IsKnot c),
        (c = b ∨ c = mirror b) ∧ jonesCoefficient c = oneCoefficient ∧
        (unreducedComplex c.word).HasRank 10 ∧
        (homologyDegrees c).Perm positiveAmbiguousWidthFourTable ∧
        rationalCanonicalLevel c knotC = 0 ∧
        (∀ p, canonicalClassAbove c p ↔ p ≤ 2) ∧
        UpperCutOrderTwo c 2 ∧ ∃ indices, Reduction.checkDegreeBlockBoundary c 1 indices = true := by
  constructor
  · intro differs
    obtain ⟨c,knotC,oriented,unitC,level,threshold,table,torsion,cert⟩ :=
      rank_five_width_four_mirror_positive_discrepancy_table b knot unit rank ten lo bounds differs
    have rankC : (unreducedComplex c.word).HasRank 10 := by
      rcases oriented with same | mirrored
      · exact same.symm ▸ ten
      · exact mirrored.symm ▸ (unreduced_mirror_hasRank b knot 10).mp ten
    exact ⟨c,knotC,oriented,unitC,rankC,table,level,threshold,torsion,cert⟩
  · rintro ⟨c,knotC,oriented,_,_,_,level,threshold,_,_⟩ agrees
    have agreesC : ∀ p, canonicalClassAbove c p ↔ rationalCanonicalClassAbove c p := by
      rcases oriented with same | mirrored
      · exact same.symm ▸ agrees
      · exact mirrored.symm ▸ (rational_modTwo_agreement_mirror b knot).mpr agrees
    have high := (rationalCanonicalClassAbove_iff c knotC 1).mp
      ((agreesC 1).mp ((threshold 1).mpr (by decide)))
    rw [level] at high
    omega

/-- The positive orientation also gives the corresponding degree support. -/
theorem rank_five_width_four_mirror_positive_discrepancy (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (disagree : ¬ ∀ p, canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) :
    ∃ (c : Braid) (knotC : IsKnot c),
      (c = b ∨ c = mirror b) ∧ jonesCoefficient c = oneCoefficient ∧
      rationalCanonicalLevel c knotC = 0 ∧
      (∀ p, canonicalClassAbove c p ↔ p ≤ 2) ∧
      (∀ g, g ∈ homologyDegrees c ↔ g ∈ positiveAmbiguousWidthFourTable) ∧
      UpperCutOrderTwo c 2 ∧ ∃ indices, Reduction.checkDegreeBlockBoundary c 1 indices = true := by
  obtain ⟨c,knotC,oriented,unitC,level,threshold,table,torsion,cert⟩ :=
    rank_five_width_four_mirror_positive_discrepancy_table b knot unit rank ten lo bounds disagree
  exact ⟨c,knotC,oriented,unitC,level,threshold,fun _ => table.mem_iff,torsion,cert⟩

end Jones.Khovanov.RationalBarNatan
