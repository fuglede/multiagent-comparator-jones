import Proofs.TwoPowerCongruenceComponents

/-! A homogeneous equation on two unit coefficients is a signed relation
between two sources. Rounding mod-four residues to zero or a signed
unit solves all such equations over the integers and preserves parity.
Regions of sources linked by zero-target equations can be treated
independently when each meets at most one nonzero target. -/

namespace Jones.Khovanov.TwoPowerCongruence

open ComponentGraph (Connected)

/-- Source columns with a nonzero coefficient in a row. -/
def rowSources (a : Fin c → Int) : List (Fin c) :=
  (List.finRange c).filter fun s => a s != 0

private theorem dot_rowSources (a x : Fin c → Int) :
    dot (rowSources a) a x = dot (List.finRange c) a x := by
  have every (cols : List (Fin c)) :
      dot (cols.filter fun s => a s != 0) a x = dot cols a x := by
    induction cols with
    | nil => rfl
    | cons s cols ih =>
      by_cases zero : a s = 0
      · simpa [dot,zero] using ih
      · simp only [dot] at ih ⊢
        simp [zero,ih]
  exact every _

private theorem dot_on_row_eq (a x y : Fin c → Int)
    (agree : ∀ s, a s ≠ 0 → x s = y s) :
    dot (List.finRange c) a x = dot (List.finRange c) a y := by
  unfold dot
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases zero : a s = 0
  · simp [zero]
  · rw [agree s zero]

private theorem dot_zero (a : Fin c → Int) : dot (List.finRange c) a (fun _ => 0) = 0 := by
  simp [dot,List.map_const',List.sum_replicate_int]

private def oddRepresentative (x : Int) : Int :=
  if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

private theorem round_congruent {x y : Int} (h : (4 : Int) ∣ x-y) :
    oddRepresentative x = oddRepresentative y := by
  have : x % 4 = y % 4 := by omega
  simp only [oddRepresentative,this]

private theorem round_neg (x : Int) : oddRepresentative (-x) = -oddRepresentative x := by
  unfold oddRepresentative
  rw [Int.neg_emod_eq_sub_emod,← Int.sub_emod_emod 4 x 4]
  have residues : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases residues with h | h | h | h <;> rw [h] <;> decide

private theorem round_parity (x : Int) : (2 : Int) ∣ x-oddRepresentative x := by
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,← Int.emod_emod_of_dvd x (by decide : (2 : Int) ∣ 4)]
  unfold oddRepresentative
  have residues : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases residues with h | h | h | h <;> rw [h] <;> decide

private theorem round_sign {z : Int} (sign : z = 1 ∨ z = -1) (x : Int) :
    oddRepresentative (z*x) = z * oddRepresentative x := by
  rcases sign with rfl | rfl <;> simp only [Int.one_mul,Int.neg_one_mul,round_neg]

private theorem sign_of_unit {z : Int} (unit : z.natAbs ≤ 1) (nonzero : z ≠ 0) :
    z = 1 ∨ z = -1 := by omega

private theorem round_homogeneous (a x : Fin c → Int)
    (unitMatrix : ∀ s, (a s).natAbs ≤ 1) (size : (rowSources a).length ≤ 2)
    (modFour : (4 : Int) ∣ dot (List.finRange c) a x) :
    dot (List.finRange c) a (oddRepresentative ∘ x) = 0 := by
  rw [← dot_rowSources a x] at modFour
  rw [← dot_rowSources a]
  have sign (s : Fin c) (hs : s ∈ rowSources a) : a s = 1 ∨ a s = -1 :=
    sign_of_unit (unitMatrix s) (by simpa using (List.mem_filter.mp hs).2)
  cases eq : rowSources a with
  | nil => rfl
  | cons s cols =>
    have ss := sign s (eq ▸ List.mem_cons_self)
    rw [eq] at modFour
    cases cols with
    | nil =>
      change (4 : Int) ∣ a s*x s + 0 at modFour
      have h := round_congruent (x := a s*x s) (y := 0) (by simpa using modFour)
      rw [round_sign ss] at h
      simpa [dot,Function.comp_def,oddRepresentative] using h
    | cons t cols =>
      have ts := sign t (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have empty : cols = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [eq,List.length_cons,List.length_cons] at size
        omega
      subst cols
      change (4 : Int) ∣ a s*x s + (a t*x t + 0) at modFour
      have h := round_congruent (x := a s*x s) (y := -(a t*x t)) (by
        simpa [Int.sub_neg] using modFour)
      rw [round_neg,round_sign ss,round_sign ts] at h
      change a s * oddRepresentative (x s) + (a t * oddRepresentative (x t) + 0) = 0
      omega

private def zeroTargetMatrix (a : Fin r → Fin c → Int) (b : Fin r → Int) : Fin r → Fin c → Int :=
  fun i s => if b i = 0 then a i s else 0

/-- Connectivity through only the zero-target equations. -/
def ZeroTargetConnected (a : Fin r → Fin c → Int) (b : Fin r → Int) (s t : Fin c) : Prop :=
  Connected (supportEdges (zeroTargetMatrix a b)) (1,s.val) (1,t.val)

/-- No component linked by zero-target rows meets two distinct
nonzero-target equations. -/
def ZeroTargetSeparates (a : Fin r → Fin c → Int) (b : Fin r → Int) : Prop :=
  ∀ i j s t, b i ≠ 0 → b j ≠ 0 → a i s ≠ 0 → a j t ≠ 0 → ZeroTargetConnected a b s t → i = j

private theorem zero_target_relation (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {i : Fin r} (zero : b i = 0) {s t : Fin c} (first : a i s ≠ 0) (second : a i t ≠ 0) :
    ZeroTargetConnected a b s t :=
  .trans (.symm (.edge (supportEdge_of_nonzero (a := zeroTargetMatrix a b)
    (i := i) (s := s) (by simpa [zeroTargetMatrix,zero] using first))))
    (.edge (supportEdge_of_nonzero (a := zeroTargetMatrix a b) (i := i) (s := t)
    (by simpa [zeroTargetMatrix,zero] using second)))

private def rowRegion (a : Fin r → Fin c → Int) (b : Fin r → Int) (i : Fin r) (s : Fin c) : Prop :=
  ∃ t, a i t ≠ 0 ∧ ZeroTargetConnected a b t s

private theorem sum_row_solutions (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (rounded : Fin r → Fin c → Int) (coeff : Fin r → Int) (rows : List (Fin r)) (nodup : rows.Nodup)
    (odd : ∀ i ∈ rows, coeff i % 2 = 1)
    (isolated : ∀ i ∈ rows, ∀ k, dot (List.finRange c) (a k) (rounded i) = if i = k then coeff i else 0) :
    ∃ m : Int, m % 2 = 1 ∧ ∃ x : Fin c → Int,
      ∀ k, dot (List.finRange c) (a k) x = m * (if k ∈ rows then b k else 0) := by
  induction rows with
  | nil =>
    exact ⟨1,by decide,fun _ => 0,fun _ => by simp [dot_zero]⟩
  | cons i rows ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nodup
    obtain ⟨m,hm,x,eq⟩ := ih distinct
      (fun j hj => odd j (List.mem_cons_of_mem _ hj))
      (fun j hj => isolated j (List.mem_cons_of_mem _ hj))
    have modCoeff := odd i List.mem_cons_self
    refine ⟨m * coeff i,by simp [Int.mul_emod,hm,modCoeff],
      fun s => coeff i * x s + (m * b i) * rounded i s,fun k => ?_⟩
    rw [dot_add_right,dot_scale_right,dot_scale_right,eq,isolated i List.mem_cons_self]
    by_cases same : k = i
    · subst k
      simp only [absent,ite_false,Int.mul_zero,ite_true,Int.zero_add,List.mem_cons_self]
      ac_rfl
    · have flipped : i ≠ k := Ne.symm same
      simp only [flipped,ite_false,Int.mul_zero,Int.add_zero,List.mem_cons,same,false_or]
      rw [← Int.mul_assoc,Int.mul_comm (coeff i) m]

/-- A mod-four solution lifts with an odd denominator if unit zero-target
rows have at most two sources and the relations they impose separate
the nonzero targets. The latter must be odd. -/
theorem odd_denominator_of_separated_zero_target_pairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (pairs : ∀ i, b i = 0 → (rowSources (a i)).length ≤ 2)
    (separate : ZeroTargetSeparates a b)
    (modFour : Soluble 2 (List.finRange r) a b) :
    SolubleWithOddDenominator (List.finRange r) a b := by
  obtain ⟨x,sol⟩ := modFour
  classical
  let f := oddRepresentative ∘ x
  let rounded (i : Fin r) (s : Fin c) := if rowRegion a b i s then f s else 0
  let coeff (i : Fin r) := dot (List.finRange c) (a i) f
  let rows := (List.finRange r).filter fun i => b i != 0
  have row_mem (i : Fin r) : i ∈ rows ↔ b i ≠ 0 := by simp [rows]
  have odd (i : Fin r) (hi : i ∈ rows) : coeff i % 2 = 1 := by
    have d := Int.dvd_trans (by decide : (2 : Int) ∣ (2 : Int)^2) (sol i (List.mem_finRange i))
    have same := dot_mod_right (List.finRange c) 2 (a i) x f (fun s _ => round_parity (x s))
    have target := oddTarget i ((row_mem i).mp hi)
    change dot (List.finRange c) (a i) f % 2 = 1
    omega
  have isolated (i : Fin r) (hi : i ∈ rows) (k : Fin r) :
      dot (List.finRange c) (a k) (rounded i) = if i = k then coeff i else 0 := by
    by_cases same : i = k
    · subst k
      simp only [ite_true,coeff]
      apply dot_on_row_eq
      intro s hs
      exact ite_eq_left ⟨s,hs,.refl _⟩
    · rw [ite_eq_right same]
      by_cases zero : b k = 0
      · by_cases touches : ∃ t, a k t ≠ 0 ∧ rowRegion a b i t
        · obtain ⟨t,kt,root,hit,path⟩ := touches
          have rowEq : dot (List.finRange c) (a k) (rounded i) = coeff k :=
            dot_on_row_eq _ _ _ (fun s ks =>
              ite_eq_left ⟨root,hit,.trans path (zero_target_relation a b zero kt ks)⟩)
          have mod : (4 : Int) ∣ dot (List.finRange c) (a k) x := by
            have d := sol k (List.mem_finRange k)
            simpa [zero] using d
          exact rowEq.trans (round_homogeneous (a k) x (unitMatrix k) (pairs k zero) mod)
        · rw [dot_on_row_eq (a k) (rounded i) (fun _ => 0) (fun s hs =>
            ite_eq_right (fun linked => touches ⟨s,hs,linked⟩)),dot_zero]
      · rw [dot_on_row_eq (a k) (rounded i) (fun _ => 0) (fun s hs =>
          ite_eq_right (fun ⟨t,ht,path⟩ => same (separate i k t s ((row_mem i).mp hi) zero ht hs path))),dot_zero]
  obtain ⟨m,hm,y,eq⟩ :=
    sum_row_solutions a b rounded coeff rows ((List.nodup_finRange r).filter _) odd isolated
  refine ⟨m,y,hm,fun k _ => ?_⟩
  by_cases zero : b k = 0 <;> simpa [row_mem,zero] using eq k

/-- Check row size and separation of the nonzero equations by the
zero-target support graph. -/
def checkSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int) : Bool :=
  let rows := List.finRange r
  (rows.all fun i => b i != 0 || decide ((rowSources (a i)).length ≤ 2)) &&
    ((supportBlocks (zeroTargetMatrix a b)).all fun B =>
      decide ((rows.filter fun i => b i != 0 && (blockColumns c B).any fun s => a i s != 0).length ≤ 1))

theorem threshold_none_of_checkSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (checked : checkSeparatedZeroTargetPairs a b = true)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (modFour : Soluble 2 (List.finRange r) a b) : threshold r c a b = none := by
  simp only [checkSeparatedZeroTargetPairs,Bool.and_eq_true] at checked
  obtain ⟨short,disjoint⟩ := checked
  have pairs (i : Fin r) (zero : b i = 0) : (rowSources (a i)).length ≤ 2 := by
    simpa [zero] using List.all_eq_true.mp short i (List.mem_finRange i)
  have separate : ZeroTargetSeparates a b := by
    intro i j s t bi bj ais ajt path
    obtain ⟨B,hB,hs,ht⟩ := connected_columns_in_supportBlock (zeroTargetMatrix a b) path
    let active := (List.finRange r).filter fun k =>
      b k != 0 && (blockColumns c B).any fun u => a k u != 0
    have size : active.length ≤ 1 := of_decide_eq_true (List.all_eq_true.mp disjoint B hB)
    have incident (k : Fin r) (bk : b k ≠ 0) (u : Fin c) (hu : u ∈ blockColumns c B)
        (aku : a k u ≠ 0) : k ∈ active :=
      List.mem_filter.mpr ⟨List.mem_finRange _,by
        rw [Bool.and_eq_true]
        exact ⟨by simpa using bk,List.any_eq_true.mpr ⟨u,hu,by simpa using aku⟩⟩⟩
    have ti := incident i bi s hs ais
    have tj := incident j bj t ht ajt
    have positive := List.length_pos_of_mem ti
    obtain ⟨k,single⟩ := List.length_eq_one_iff.mp (by omega : active.length = 1)
    exact (List.mem_singleton.mp (single ▸ ti)).trans (List.mem_singleton.mp (single ▸ tj)).symm
  exact (threshold_none_iff r c a b).mpr
    (odd_denominator_of_separated_zero_target_pairs a b unitMatrix oddTarget pairs separate modFour)

end Jones.Khovanov.TwoPowerCongruence
