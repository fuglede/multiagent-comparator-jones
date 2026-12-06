import Proofs.TwoPowerCongruenceSolver

/-! A unit-entry system on two sources has a finite threshold at most two.
The exponent-two case has a singleton equation and two paired equations
with opposite relative signs. -/

namespace Jones.Khovanov.TwoPowerCongruence

/-- Two rows couple the same sources with opposite relative signs, and a
third row involves only the second source. All three targets are nonzero. -/
def TwoSourcePattern (p q b : Fin r → Int) : Prop :=
  ∃ i j k, p i = 0 ∧ q i ≠ 0 ∧ p j ≠ 0 ∧ q j ≠ 0 ∧ p k ≠ 0 ∧ q k ≠ 0 ∧
    p j * q k = -(p k * q j) ∧ b i ≠ 0 ∧ b j ≠ 0 ∧ b k ≠ 0

/-- A signed three-row obstruction on some ordered pair of distinct
source columns. -/
def MatrixTwoSourcePattern (a : Fin r → Fin c → Int) (b : Fin r → Int) : Prop :=
  ∃ s t, s ≠ t ∧ TwoSourcePattern (fun i => a i s) (fun i => a i t) b

theorem MatrixTwoSourcePattern.of_reindex (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (rows : Fin r' → Fin r) (cols : Fin c' → Fin c)
    (injective : ∀ s t, cols s = cols t → s = t)
    (pattern : MatrixTwoSourcePattern (fun i s => a (rows i) (cols s)) (b ∘ rows)) :
    MatrixTwoSourcePattern a b := by
  obtain ⟨s,t,ne,i,j,k,zero,qi,pj,qj,pk,qk,sign,bi,bj,bk⟩ := pattern
  exact ⟨cols s,cols t,fun same => ne (injective s t same),
    rows i,rows j,rows k,zero,qi,pj,qj,pk,qk,sign,bi,bj,bk⟩

private def PairSoluble (m : Int) (p q b : Fin r → Int) : Prop :=
  ∃ x y : Int, ∀ i, m ∣ b i - (p i * x + q i * y)

private theorem pair_swap (m : Int) (p q b : Fin r → Int) :
    PairSoluble m p q b ↔ PairSoluble m q p b := by
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨y,x,fun i => by simpa [Int.add_comm] using h i⟩

private theorem unitCases {z : Int} (h : z.natAbs ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by omega

private def centeredFour (x : Int) : Int := if x % 4 = 3 then -1 else x % 4

private theorem centeredFour_bounds (x : Int) : -1 ≤ centeredFour x ∧ centeredFour x ≤ 2 := by
  unfold centeredFour
  split <;> omega

private theorem centeredFour_diff (x : Int) : (4 : Int) ∣ centeredFour x - x := by
  rw [Int.dvd_iff_emod_eq_zero]
  unfold centeredFour
  split <;> omega

private theorem centeredFour_sol (p q b : Fin r → Int) {x y : Int}
    (h : ∀ i, (4 : Int) ∣ b i - (p i * x + q i * y)) :
    ∀ i, (4 : Int) ∣ b i - (p i * centeredFour x + q i * centeredFour y) := by
  intro i
  have delta : (4 : Int) ∣ (p i * centeredFour x - p i * x) + (q i * centeredFour y - q i * y) := by
    rw [← Int.mul_sub,← Int.mul_sub]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (centeredFour_diff x))
      (Int.dvd_mul_of_dvd_right (centeredFour_diff y))
  have d := Int.dvd_sub (h i) delta
  rwa [show b i - (p i * x + q i * y) -
    (p i * centeredFour x - p i * x + (q i * centeredFour y - q i * y)) =
    b i - (p i * centeredFour x + q i * centeredFour y) by omega] at d

private theorem small_row_exact {p q b x y : Int}
    (pu : p.natAbs ≤ 1) (qu : q.natAbs ≤ 1) (bu : b.natAbs ≤ 1)
    (xs : -1 ≤ x ∧ x ≤ 1) (ys : -1 ≤ y ∧ y ≤ 1)
    (sol : (4 : Int) ∣ b - (p*x + q*y)) : b = p*x + q*y := by
  rcases unitCases pu with rfl | rfl | rfl <;> rcases unitCases qu with rfl | rfl | rfl <;>
    simp only [Int.neg_one_mul,Int.zero_mul,Int.one_mul] at sol ⊢ <;> omega

private theorem even_row_target {p q b x y : Int}
    (bu : b.natAbs ≤ 1) (xe : (2 : Int) ∣ x) (ye : (2 : Int) ∣ y)
    (sol : (4 : Int) ∣ b - (p*x + q*y)) : b = 0 := by
  have lhs := Int.dvd_add (Int.dvd_mul_of_dvd_right (b := p) xe)
    (Int.dvd_mul_of_dvd_right (b := q) ye)
  have diff := Int.dvd_trans (by decide : (2 : Int) ∣ 4) sol
  have target := Int.dvd_add diff lhs
  rw [Int.sub_add_cancel] at target
  omega

private theorem row_at_two_one {p q b : Int}
    (pu : p.natAbs ≤ 1) (qu : q.natAbs ≤ 1) (bu : b.natAbs ≤ 1)
    (sol : (4 : Int) ∣ b - (p*2 + q)) :
    (p = 0 → b = q) ∧ (p ≠ 0 → q ≠ 0 ∧ b = -q) := by
  rcases unitCases pu with rfl | rfl | rfl <;> rcases unitCases qu with rfl | rfl | rfl <;>
    omega

private theorem unit_digits {p q : Int} (pu : p.natAbs ≤ 1) (qu : q.natAbs ≤ 1)
    (np : p ≠ 0) (nq : q ≠ 0) : p = q ∨ p = -q := by omega

private theorem incompatible_rows_mod_eight {p q b : Fin r → Int} {i j k : Fin r}
    (qu : ∀ t, (q t).natAbs ≤ 1) (ci : q i ≠ 0) (cj : q j ≠ 0) (ck : q k ≠ 0)
    (lo : p i = 0) (plus : p j = q j) (minus : p k = -q k)
    (bi : b i = q i) (bj : b j = -q j) (bk : b k = -q k) :
    ¬ PairSoluble 8 p q b := by
  rintro ⟨x,y,sol⟩
  have hi := sol i
  have hj := sol j
  have hk := sol k
  rw [lo,bi] at hi
  rw [plus,bj] at hj
  rw [minus,bk] at hk
  rcases unitCases (qu i) with qi | qi | qi <;>
    rcases unitCases (qu j) with qj | qj | qj <;>
    rcases unitCases (qu k) with qk | qk | qk <;>
    simp only [qi,qj,qk,Int.neg_neg,Int.neg_one_mul,Int.zero_mul,Int.one_mul] at * <;>
    omega

private theorem paired_one (p q b : Fin r → Int)
    (pu : ∀ i, (p i).natAbs ≤ 1) (qu : ∀ i, (q i).natAbs ≤ 1)
    (bu : ∀ i, (b i).natAbs ≤ 1)
    (sol : ∀ i, (4 : Int) ∣ b i - (p i*2 + q i)) :
    PairSoluble 0 p q b ∨ (TwoSourcePattern p q b ∧ ¬ PairSoluble 8 p q b) := by
  have eqs (i : Fin r) := row_at_two_one (pu i) (qu i) (bu i) (sol i)
  by_cases single : ∃ i, p i = 0 ∧ q i ≠ 0
  · obtain ⟨i,lo,ci⟩ := single
    by_cases plus : ∃ j, p j ≠ 0 ∧ p j = q j
    · obtain ⟨j,pj,plus⟩ := plus
      by_cases minus : ∃ k, p k ≠ 0 ∧ p k = -q k
      · obtain ⟨k,pk,minus⟩ := minus
        obtain ⟨cj,bj⟩ := (eqs j).2 pj
        obtain ⟨ck,bk⟩ := (eqs k).2 pk
        have bi := (eqs i).1 lo
        refine .inr ⟨⟨i,j,k,lo,ci,pj,cj,pk,ck,?_,?_,?_,?_⟩,
          incompatible_rows_mod_eight qu ci cj ck lo plus minus bi bj bk⟩
        · rw [plus,minus,Int.neg_mul,Int.neg_neg,Int.mul_comm]
        · simpa only [bi] using ci
        · omega
        · omega
      · refine .inl ⟨-2,1,fun k => ?_⟩
        rw [Int.zero_dvd,Int.mul_one,Int.sub_eq_zero]
        by_cases pk : p k = 0
        · simp [pk,(eqs k).1 pk]
        · obtain ⟨ck,bk⟩ := (eqs k).2 pk
          have same := (unit_digits (pu k) (qu k) pk ck).resolve_right (fun h => minus ⟨k,pk,h⟩)
          rw [bk,same]
          omega
    · refine .inl ⟨2,1,fun k => ?_⟩
      rw [Int.zero_dvd,Int.mul_one,Int.sub_eq_zero]
      by_cases pk : p k = 0
      · simp [pk,(eqs k).1 pk]
      · obtain ⟨ck,bk⟩ := (eqs k).2 pk
        have opp := (unit_digits (pu k) (qu k) pk ck).resolve_left (fun h => plus ⟨k,pk,h⟩)
        rw [bk,opp]
        omega
  · refine .inl ⟨0,-1,fun i => ?_⟩
    rw [Int.zero_dvd,Int.mul_zero,Int.zero_add,Int.mul_neg,Int.mul_one,Int.sub_eq_zero]
    by_cases pi : p i = 0
    · have qi : q i = 0 := Classical.byContradiction fun h => single ⟨i,pi,h⟩
      rw [(eqs i).1 pi,qi,Int.neg_zero]
    · exact ((eqs i).2 pi).2

private theorem pair_sign_scale (m : Int) (p q b : Fin r → Int) (u : Int) (sign : u = -1 ∨ u = 1) :
    PairSoluble m p (fun i => q i * u) b ↔ PairSoluble m p q b := by
  rcases sign with rfl | rfl
  · constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨x,-y,fun i => by
      simpa [Int.mul_neg,Int.neg_mul] using h i⟩
  · simp [Int.mul_one]

private theorem pattern_sign_scale (p q b : Fin r → Int) (u : Int) (sign : u = -1 ∨ u = 1)
    (pattern : TwoSourcePattern p (fun i => q i * u) b) : TwoSourcePattern p q b := by
  rcases sign with rfl | rfl
  · obtain ⟨i,j,k,lo,qi,pj,qj,pk,qk,rel,bi,bj,bk⟩ := pattern
    change p j * (q k * -1) = -(p k * (q j * -1)) at rel
    simp only [Int.mul_neg,Int.mul_one,Int.neg_neg] at rel
    have signed := congrArg (fun z : Int => -z) rel
    refine ⟨i,j,k,lo,?_,pj,?_,pk,?_,by simpa only [Int.neg_neg] using signed,bi,bj,bk⟩
    · intro zero
      exact qi (by simp [zero])
    · intro zero
      exact qj (by simp [zero])
    · intro zero
      exact qk (by simp [zero])
  · simpa only [Int.mul_one] using pattern

private theorem paired_signed (p q b : Fin r → Int) (u : Int)
    (pu : ∀ i, (p i).natAbs ≤ 1) (qu : ∀ i, (q i).natAbs ≤ 1) (bu : ∀ i, (b i).natAbs ≤ 1)
    (sign : u = -1 ∨ u = 1)
    (sol : ∀ i, (4 : Int) ∣ b i - (p i*2 + q i*u)) :
    PairSoluble 0 p q b ∨ (TwoSourcePattern p q b ∧ ¬ PairSoluble 8 p q b) := by
  have scaled i : (q i * u).natAbs ≤ 1 := by
    rw [Int.natAbs_mul,show u.natAbs = 1 by rcases sign with rfl | rfl <;> decide, Nat.mul_one]
    exact qu i
  rcases paired_one p (fun i => q i*u) b pu scaled bu sol with exactSol | ⟨pattern,bad⟩
  · exact .inl ((pair_sign_scale 0 p q b u sign).mp exactSol)
  · exact .inr ⟨pattern_sign_scale p q b u sign pattern,fun h => bad ((pair_sign_scale 8 p q b u sign).mpr h)⟩

private theorem pair_four_cases (p q b : Fin r → Int)
    (pu : ∀ i, (p i).natAbs ≤ 1) (qu : ∀ i, (q i).natAbs ≤ 1) (bu : ∀ i, (b i).natAbs ≤ 1)
    (sol : PairSoluble 4 p q b) :
    PairSoluble 0 p q b ∨
      ((TwoSourcePattern p q b ∨ TwoSourcePattern q p b) ∧ ¬ PairSoluble 8 p q b) := by
  obtain ⟨x,y,h⟩ := sol
  let x' := centeredFour x
  let y' := centeredFour y
  have xb : -1 ≤ x' ∧ x' ≤ 2 := centeredFour_bounds x
  have yb : -1 ≤ y' ∧ y' ≤ 2 := centeredFour_bounds y
  have residue : ∀ i, (4 : Int) ∣ b i - (p i*x' + q i*y') := centeredFour_sol p q b h
  by_cases xe : (2 : Int) ∣ x'
  · by_cases ye : (2 : Int) ∣ y'
    · exact .inl ⟨0,0,fun i => by simp [even_row_target (bu i) xe ye (residue i)]⟩
    · by_cases two : x' = 2
      · rcases paired_signed p q b y' pu qu bu (by omega) (by simpa only [two] using residue)
          with exactSol | ⟨pattern,bad⟩
        · exact .inl exactSol
        · exact .inr ⟨.inl pattern,bad⟩
      · refine .inl ⟨x',y',fun i => ?_⟩
        simp [small_row_exact (pu i) (qu i) (bu i) (by omega) (by omega) (residue i)]
  · by_cases two : y' = 2
    · have swapped (i : Fin r) : (4 : Int) ∣ b i - (q i*2 + p i*x') := by
        simpa only [two,Int.add_comm] using residue i
      rcases paired_signed q p b x' qu pu bu (by omega) swapped with exactSol | ⟨pattern,bad⟩
      · exact .inl ((pair_swap 0 p q b).mpr exactSol)
      · exact .inr ⟨.inr pattern,fun h => bad ((pair_swap 8 p q b).mp h)⟩
    · refine .inl ⟨x',y',fun i => ?_⟩
      simp [small_row_exact (pu i) (qu i) (bu i) (by omega) (by omega) (residue i)]

private theorem two_column_soluble_iff (j : Nat) (a : Fin r → Fin 2 → Int) (b : Fin r → Int) :
    Soluble j (List.finRange r) a b ↔ PairSoluble ((2 : Int)^j) (fun i => a i 0) (fun i => a i 1) b := by
  have dot_two (p x : Fin 2 → Int) : dot (List.finRange 2) p x = p 0*x 0 + p 1*x 1 := by
    change dot [0,1] p x = _
    simp [dot]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x 0,x 1,fun i => by simpa only [dot_two] using h i (List.mem_finRange i)⟩
  · rintro ⟨x,y,h⟩
    refine ⟨fun s => if s = 0 then x else y,fun i _ => ?_⟩
    rw [dot_two]
    simpa using h i

/-- In a unit-bounded two-column system, a finite exponent above one
is exactly two and forces a signed three-row obstruction. -/
theorem threshold_two_source_pattern (a : Fin r → Fin 2 → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (e : Nat) (finite : threshold r 2 a b = some e) (atLeast : 2 ≤ e) :
    e = 2 ∧ (TwoSourcePattern (fun i => a i 0) (fun i => a i 1) b ∨
      TwoSourcePattern (fun i => a i 1) (fun i => a i 0) b) := by
  have four : Soluble 2 (List.finRange r) a b :=
    (threshold_valid 2 r 2 a b).mpr (by simpa only [finite,Allows] using atLeast)
  rcases pair_four_cases (fun i => a i 0) (fun i => a i 1) b
    (fun i => unitMatrix i 0) (fun i => unitMatrix i 1) unitTarget
    ((two_column_soluble_iff 2 a b).mp four) with ⟨x,y,exactSol⟩ | ⟨pattern,bad⟩
  · have beyond := (two_column_soluble_iff (e+1) a b).mpr
      ⟨x,y,fun i => Int.zero_dvd.mp (exactSol i) ▸ Int.dvd_zero _⟩
    exact False.elim (((threshold_eq_some_iff e r 2 a b).mp finite).2 beyond)
  · have notEight : ¬ Soluble 3 (List.finRange r) a b :=
      fun h => bad ((two_column_soluble_iff 3 a b).mp h)
    have upper : ¬ 3 ≤ e := by
      intro large
      exact notEight ((threshold_valid 3 r 2 a b).mpr (by simpa only [finite,Allows] using large))
    exact ⟨by omega,pattern⟩

/-- At most two columns force any exponent above one to be two and
give the signed three-row obstruction in the original matrix. -/
theorem threshold_two_source_pattern_of_columns (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (columns : c ≤ 2) (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (e : Nat) (finite : threshold r c a b = some e) (atLeast : 2 ≤ e) :
    e = 2 ∧ MatrixTwoSourcePattern a b := by
  by_cases two : c = 2
  · subst c
    obtain ⟨eq, forward | reverse⟩ := threshold_two_source_pattern a b unitMatrix unitTarget e finite atLeast
    · exact ⟨eq,0,1,by decide,forward⟩
    · exact ⟨eq,1,0,by decide,reverse⟩
  · have bound := Nat.le_trans
      (threshold_exponent_bound a b 0 e (fun i => ⟨unitTarget i,unitMatrix i⟩) finite)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : c ≤ 1)))
    simp at bound
    omega

end Jones.Khovanov.TwoPowerCongruence
