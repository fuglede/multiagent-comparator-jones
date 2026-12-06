import Proofs.KhovanovRankFiveNarrow

/-! Bidegree tables of two signed cancellation pairs in a diagonal
interval of width four. The nonzero levels are read in path order. -/

namespace Jones.Khovanov.Reduction

open Pivot (QuantumPair)

private def pathTable (s h x a k y b : Int) : BigradedBasis :=
  [(0,s),(h,x),(h+1,x+a),(k,y),(k+1,y+b)]

/-- The two bidegree tables that admit both a zero and a nonzero
survivor in diagonal width four. -/
def positiveAmbiguousWidthFourTable : BigradedBasis := pathTable 2 0 0 6 1 2 4
def negativeAmbiguousWidthFourTable : BigradedBasis := pathTable (-2) (-1) (-6) 6 (-2) (-6) 4

/-- Possible nonzero levels and their ordered ordinary bidegree tables. -/
def widthFourPathTables : List (Int × BigradedBasis) :=
  [ (10, pathTable 10 (-4) 0 6 (-2) 6 4),
    (2, positiveAmbiguousWidthFourTable),
    (-2, negativeAmbiguousWidthFourTable),
    (-10, pathTable (-10) 3 (-6) 6 1 (-10) 4),
    (10, pathTable 10 (-4) 0 4 (-2) 4 6),
    (-2, pathTable (-2) 2 0 4 1 (-2) 6),
    (2, pathTable 2 (-3) (-4) 4 (-2) (-4) 6),
    (-10, pathTable (-10) 3 (-4) 4 1 (-10) 6),
    (8, pathTable 8 (-2) 0 4 0 4 4),
    (8, pathTable 8 (-4) 0 4 (-2) 4 4),
    (-8, pathTable (-8) 3 (-4) 4 1 (-8) 4),
    (-8, pathTable (-8) 1 (-4) 4 (-1) (-8) 4) ]

private theorem widthFour_path_coordinates (s h x a k y b lo : Int)
    (pGap : a = 4 ∨ a = 6) (rGap : b = 4 ∨ b = 6) (nonzero : s ≠ 0)
    (bounds : ∀ g ∈ pathTable s h x a k y b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (start : (if h % 2 = 0 then x else x + a) = 0)
    (join : (if h % 2 = 0 then x + a else x) = (if k % 2 = 0 then y else y + b))
    (finish : (if k % 2 = 0 then y + b else y) = s) :
    (s, pathTable s h x a k y b) ∈ widthFourPathTables := by
  have f := bounds (0,s) (by simp [pathTable])
  have p := bounds (h,x) (by simp [pathTable])
  have p' := bounds (h+1,x+a) (by simp [pathTable])
  have r := bounds (k,y) (by simp [pathTable])
  have r' := bounds (k+1,y+b) (by simp [pathTable])
  dsimp only at f p p' r r'
  rcases pGap with rfl | rfl <;> rcases rGap with rfl | rfl <;>
    by_cases hEven : h % 2 = 0 <;> by_cases kEven : k % 2 = 0 <;>
    simp only [hEven, kEven, ite_true, ite_false] at start join finish
  · have coordinates : h = -4 ∧ k = -2 ∨ h = -2 ∧ k = 0 := by omega
    have xEq : x = 0 := by omega
    have yEq : y = 4 := by omega
    have sEq : s = 8 := by omega
    rcases coordinates with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [xEq,yEq,sEq] <;> decide +kernel
  · omega
  · omega
  · have coordinates : h = 3 ∧ k = 1 ∨ h = 1 ∧ k = -1 := by omega
    have xEq : x = -4 := by omega
    have yEq : y = -8 := by omega
    have sEq : s = -8 := by omega
    rcases coordinates with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [xEq,yEq,sEq] <;> decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = 10 ∧ h = -4 ∧ x = 0 ∧ k = -2 ∧ y = 4 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = -2 ∧ h = 2 ∧ x = 0 ∧ k = 1 ∧ y = -2 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = 2 ∧ h = -3 ∧ x = -4 ∧ k = -2 ∧ y = -4 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = -10 ∧ h = 3 ∧ x = -4 ∧ k = 1 ∧ y = -10 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = 10 ∧ h = -4 ∧ x = 0 ∧ k = -2 ∧ y = 6 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = 2 ∧ h = 0 ∧ x = 0 ∧ k = 1 ∧ y = 2 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = -2 ∧ h = -1 ∧ x = -6 ∧ k = -2 ∧ y = -6 := by omega
    decide +kernel
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : s = -10 ∧ h = 3 ∧ x = -6 ∧ k = 1 ∧ y = -10 := by omega
    decide +kernel
  · omega
  · omega
  · omega
  · omega

/-- A nonzero free degree and two directed cancellations of quantum
increase at least four force one of the checked width-four tables. -/
theorem widthFourPathTables_complete (s lo : Int) (p r : QuantumPair)
    (bounds : ∀ g ∈ [(0,s),p.source,p.target,r.source,r.target],
      lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (pGap : 4 ≤ p.target.2 - p.source.2) (rGap : 4 ≤ r.target.2 - r.source.2)
    (pEven : p.target.2 % 2 = p.source.2 % 2) (rEven : r.target.2 % 2 = r.source.2 % 2)
    (nonzero : s ≠ 0) (start : edgeStart p = 0) (join : edgeEnd p = edgeStart r) (finish : edgeEnd r = s) :
    (s, [(0,s),p.source,p.target,r.source,r.target]) ∈ widthFourPathTables := by
  have pSource := bounds p.source (by simp)
  have pTarget := bounds p.target (by simp)
  have rSource := bounds r.source (by simp)
  have rTarget := bounds r.target (by simp)
  have pStep := p.adjacent
  have rStep := r.adjacent
  let a := p.target.2 - p.source.2
  let b := r.target.2 - r.source.2
  have shortP : a = 4 ∨ a = 6 := by dsimp only [a]; omega
  have shortR : b = 4 ∨ b = 6 := by dsimp only [b]; omega
  have aEq : p.source.2 + a = p.target.2 := by dsimp only [a]; omega
  have bEq : r.source.2 + b = r.target.2 := by dsimp only [b]; omega
  have table : pathTable s p.source.1 p.source.2 a r.source.1 r.source.2 b =
      [(0,s),p.source,p.target,r.source,r.target] := by
    have pEq : (p.source.1 + 1,p.source.2 + a) = p.target := Prod.ext pStep.symm aEq
    have rEq : (r.source.1 + 1,r.source.2 + b) = r.target := Prod.ext rStep.symm bEq
    simp only [pathTable, pEq, rEq]
  rw [← table]
  apply widthFour_path_coordinates _ _ _ _ _ _ _ _ shortP shortR nonzero (table ▸ bounds)
  · simpa only [aEq, edgeStart] using start
  · simpa only [aEq, bEq, edgeStart, edgeEnd] using join
  · simpa only [bEq, edgeEnd] using finish

theorem widthFourPathTables_nodup : ∀ a ∈ widthFourPathTables, a.2.Nodup := by decide +kernel

theorem widthFourPathTables_length : ∀ a ∈ widthFourPathTables, a.2.length = 5 := by decide +kernel

theorem widthFourPathTables_length_pairing :
    ∀ a ∈ widthFourPathTables,
      let rise₁ := (a.2[2]?.getD (0,0)).2 - (a.2[1]?.getD (0,0)).2
      let rise₂ := (a.2[4]?.getD (0,0)).2 - (a.2[3]?.getD (0,0)).2
      ((a.1 = 8 ∨ a.1 = -8) ∧ rise₁ = 4 ∧ rise₂ = 4) ∨
        ((a.1 = 2 ∨ a.1 = -2 ∨ a.1 = 10 ∨ a.1 = -10) ∧
          ((rise₁ = 4 ∧ rise₂ = 6) ∨ (rise₁ = 6 ∧ rise₂ = 4))) := by decide +kernel

theorem widthFourPathTables_level_of_subset : ∀ a ∈ widthFourPathTables, ∀ b ∈ widthFourPathTables,
    (∀ q ∈ a.2, q ∈ b.2) → a.1 = b.1 := by decide +kernel

theorem widthFourPathTables_of_mem_zero : ∀ a ∈ widthFourPathTables, (0,0) ∈ a.2 →
    (a.1 = 2 ∧ a.2 = positiveAmbiguousWidthFourTable) ∨
      (a.1 = -2 ∧ a.2 = negativeAmbiguousWidthFourTable) := by decide +kernel

theorem pair_table_swap (s : Int) (p r : QuantumPair) :
    [(0,s),p.source,p.target,r.source,r.target].Perm [(0,s),r.source,r.target,p.source,p.target] :=
  (List.perm_append_comm (l₁ := [p.source,p.target]) (l₂ := [r.source,r.target])).cons (0,s)

/-- A nonzero mod-two level at rank five with vanishing first
differential has one of the checked ordered path tables. -/
theorem rank_five_width_four_modTwo_tables (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (firstZero : ∀ h : (ofBraid b).differential.Homology,
      BarNatanConjugation.firstDifferential h = (ofBraid b).differential.zeroClass) :
    ∃ s : Int, (∀ q, canonicalClassAbove b q ↔ q ≤ s) ∧ (0,s) ∈ homologyDegrees b ∧
      (s = 0 ∨ ∃ tab, (s,tab) ∈ widthFourPathTables ∧ (homologyDegrees b).Perm tab) := by
  obtain ⟨s,p,r,table,level,minGap,order,_⟩ := rank_five_pairs_of_first_zero b knot rank firstZero
  refine ⟨s,level,table.mem_iff.mpr List.mem_cons_self,?_⟩
  by_cases zero : s = 0
  · exact .inl zero
  · apply Or.inr
    have balance (q : Int) : quantumIndicator q (edgeStart p) - quantumIndicator q (edgeEnd p) +
        (quantumIndicator q (edgeStart r) - quantumIndicator q (edgeEnd r)) = quantumIndicator q 0 - quantumIndicator q s := by
      simpa [contribution_eq_edge,oneCoefficient,quantumIndicator,eq_comm] using
        unit_jones_pairing_balance b unit (pairs := [p,r]) table q
    have shape (p r : QuantumPair) (perm : (homologyDegrees b).Perm [(0,s),p.source,p.target,r.source,r.target])
        (pGap : 4 ≤ p.target.2 - p.source.2) (rGap : 4 ≤ r.target.2 - r.source.2)
        (start : edgeStart p = 0) (join : edgeEnd p = edgeStart r) (finish : edgeEnd r = s) :
        ∃ tab, (s,tab) ∈ widthFourPathTables ∧ (homologyDegrees b).Perm tab := by
      have even (g : Int × Int) (hg : g ∈ [(0,s),p.source,p.target,r.source,r.target]) :
          g.2 % 2 = 0 := homology_degree_quantum_even b knot (perm.mem_iff.mpr hg)
      refine ⟨_, widthFourPathTables_complete s lo p r (fun g hg => bounds g (perm.mem_iff.mpr hg)) pGap rGap ?_ ?_ zero start join finish, perm⟩
      · exact (even _ (by simp)).trans (even _ (by simp)).symm
      · exact (even _ (by simp)).trans (even _ (by simp)).symm
    rcases two_pair_quantum_path _ _ _ _ s (edge_not_loop p) (edge_not_loop r) zero balance with
      ⟨start,join,finish⟩ | ⟨start,join,finish⟩
    · exact shape p r table minGap (Int.le_trans minGap order) start join finish
    · exact shape r p (table.trans (pair_table_swap s p r)) (Int.le_trans minGap order) minGap start join finish

end Jones.Khovanov.Reduction
