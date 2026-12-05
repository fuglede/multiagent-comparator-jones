import Proofs.BoundaryDoubleReduction
import Proofs.KhovanovAdequacy
import Proofs.SmoothingIdentityDiagram

/-!
# Adequacy for the surviving five-strand sign profiles

For each profile one constant state contains cap and cup smoothings
at two distant indices, with two occurrences at each. A single
flip lowers the circle count.
-/

namespace Jones.BoundaryDouble

open Khovanov Khovanov.Adequacy

private abbrev cap {n : Nat} (i : Fin n) : Fin n × Routing := (i,.capCup)

private theorem componentCount_cycle (u v : ResolvedRows n) :
    componentCount (u ++ v) = componentCount (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons row rest ih =>
    rw [List.cons_append, CircularSmoothingGraph.componentCount_cons_append, List.append_assoc, ih]
    simp [List.append_assoc]

private theorem delete_vertical (front back : ResolvedRows n) (i : Fin n) :
    componentCount (front ++ (i,.vertical) :: back) = componentCount (front ++ back) := by
  rw [componentCount_cycle front, List.cons_append, SmoothingBlockReduction.componentCount_vertical_cons,
    componentCount_cycle back front]

private def nonvertical (row : Fin n × Routing) : Bool :=
  match row.2 with
  | .vertical => false
  | _ => true

private theorem filter_vertical (front rows : ResolvedRows n) :
    componentCount (front ++ rows) =
      componentCount (front ++ rows.filter nonvertical) := by
  induction rows generalizing front with
  | nil => rfl
  | cons row tail ih =>
    have keep (r : Fin n × Routing) :
        componentCount (front ++ r :: tail) =
          componentCount (front ++ r :: tail.filter nonvertical) := by
      exact (congrArg componentCount (List.append_assoc front [r] tail)).symm.trans
        ((ih (front ++ [r])).trans
          (congrArg componentCount (List.append_assoc front [r] (tail.filter nonvertical))))
    obtain ⟨i,route⟩ := row
    cases route with
    | vertical => simpa [List.filter_cons, nonvertical, delete_vertical] using ih front
    | capCup => exact keep _
    | crossed => exact keep _

private theorem permute_distant_caps (front : ResolvedRows n) {u v : List (Fin n)}
    (perm : u.Perm v)
    (apart : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val) :
    componentCount (front ++ u.map cap) = componentCount (front ++ v.map cap) := by
  induction perm generalizing front with
  | nil => rfl
  | cons a perm ih =>
    simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using
      ih (front ++ [cap a]) (fun i hi j hj => apart i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
  | swap a b tail =>
    by_cases same : a = b
    · subst b
      rfl
    · exact DistantResolution.componentCount_commute front (tail.map cap) (cap b) (cap a)
        (apart b List.mem_cons_self a (List.mem_cons_of_mem _ List.mem_cons_self) (Ne.symm same))
  | trans p q ih₁ ih₂ =>
    exact (ih₁ front apart).trans (ih₂ front
      (fun i hi j hj => apart i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj)))

private theorem distant_of_pair (i j : Fin n) (apart : i.val+1 < j.val) (w : List (Fin n))
    (members : ∀ k ∈ w, k = i ∨ k = j) :
    ∀ a ∈ w, ∀ b ∈ w, a ≠ b → a.val+1 < b.val ∨ b.val+1 < a.val := by
  intro a ha b hb different
  obtain rfl | rfl := members a ha <;> obtain rfl | rfl := members b hb
  · exact False.elim (different rfl)
  · exact .inl apart
  · exact .inr apart
  · exact False.elim (different rfl)

private theorem normalized_counts :
    ∀ i j : Fin 4, i.val+1 < j.val →
      componentCount [cap i, cap i, cap j, cap j] = 5 ∧
      componentCount [cap i, cap j, cap j] = 4 ∧
      componentCount [cap j, cap i, cap i, cap j] = 5 ∧
      componentCount [cap i, cap i, cap j] = 4 ∧
      ∀ k : Fin 4, k ≠ i → k ≠ j →
        componentCount [cap k, cap i, cap i, cap j, cap j] = 4 := by
  decide +kernel

private def capSign (base : Bool) : Sign :=
  if base then .positive else .negative

private theorem profile_distant_sign (left right : Sign) :
    ∃ (base : Bool) (i j : Fin 4), i.val+1 < j.val ∧
      ∀ k : Fin 4, fiveStrandSign left right k.val = capSign base ↔ k = i ∨ k = j := by
  cases left <;> cases right
  · exact ⟨true,0,3,by decide,by decide +kernel⟩
  · exact ⟨true,0,2,by decide,by decide +kernel⟩
  · exact ⟨false,0,2,by decide,by decide +kernel⟩
  · exact ⟨false,0,3,by decide,by decide +kernel⟩

private def capIndices (base : Bool) (w : BraidWord n) : List (Fin n) :=
  (w.filter fun c => decide (c.sign = capSign base)).map Crossing.index

private theorem filter_smoothingRows (base : Bool) (w : BraidWord n) :
    (w.map (smoothingRow base)).filter nonvertical = (capIndices base w).map cap := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨i,s⟩ := c
    cases base <;> cases s <;>
      simp [List.filter_cons, nonvertical, smoothingRow, capIndices, capSign] at ih ⊢ <;> rw [ih]

private theorem count_capIndices {p : Prop} [Decidable p] (base : Bool) (w : BraidWord n) (k : Fin n)
    (all : ∀ c ∈ w, c.index = k → (c.sign = capSign base ↔ p)) :
    (capIndices base w).count k = if p then (w.map Crossing.index).count k else 0 := by
  classical
  induction w with
  | nil => simp [capIndices]
  | cons c w ih =>
    have tail := ih (fun d hd => all d (List.mem_cons_of_mem _ hd))
    by_cases same : c.index = k
    · have atC := all c List.mem_cons_self same
      by_cases hp : p
      · simp [capIndices, atC.mpr hp, same, hp] at tail ⊢
        omega
      · have signNe : c.sign ≠ capSign base := fun h => hp (atC.mp h)
        simpa [capIndices, signNe, hp] using tail
    · have compare : (c.index == k) = false := beq_eq_false_iff_ne.mpr same
      by_cases sign : c.sign = capSign base <;>
        simpa [capIndices, sign, List.count_cons, compare] using tail

private theorem rotated_smoothing_count (base : Bool) (front back : BraidWord n)
    (row : Fin n × Routing) :
    componentCount (front.map (smoothingRow base) ++ row :: back.map (smoothingRow base)) =
      componentCount (row :: (capIndices base (back ++ front)).map cap) := by
  rw [componentCount_cycle (front.map (smoothingRow base)), List.cons_append, ← List.map_append]
  simpa only [List.singleton_append, filter_smoothingRows] using
    filter_vertical [row] ((back ++ front).map (smoothingRow base))

private theorem smoothingRow_same (base : Bool) (c : Crossing n)
    (same : c.sign = capSign base) :
    smoothingRow base c = cap c.index ∧ smoothingRow (!base) c = (c.index,.vertical) := by
  obtain ⟨i,s⟩ := c
  cases base <;> cases s <;> simp_all [smoothingRow, capSign]

private theorem smoothingRow_other (base : Bool) (c : Crossing n)
    (other : c.sign ≠ capSign base) :
    smoothingRow base c = (c.index,.vertical) ∧ smoothingRow (!base) c = cap c.index := by
  obtain ⟨i,s⟩ := c
  cases base <;> cases s <;> simp_all [smoothingRow, capSign]

private theorem corner_adequate (base : Bool) (w : BraidWord 4) (i j : Fin 4)
    (apart : i.val+1 < j.val)
    (counts : ∀ k : Fin 4, (w.map Crossing.index).count k = 2)
    (signs : ∀ c ∈ w, c.sign = capSign base ↔ c.index = i ∨ c.index = j) :
    IsAdequateAt ⟨4,w⟩ base := by
  apply isAdequateAt_of_smoothing_counts
  intro front back c split
  change w = front ++ c :: back at split
  change componentCount (front.map (smoothingRow base) ++ smoothingRow (!base) c :: back.map (smoothingRow base)) <
    componentCount (w.map (smoothingRow base))
  rw [split, List.map_append, List.map_cons, rotated_smoothing_count, rotated_smoothing_count]
  let rest := capIndices base (back ++ front)
  have tail_signs (d : Crossing 4) (hd : d ∈ back ++ front) :
      d.sign = capSign base ↔ d.index = i ∨ d.index = j := by
    apply signs d
    rw [split]
    rcases List.mem_append.mp hd with after | before
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
    · exact List.mem_append_left _ before
  have count_rest (k : Fin 4) : rest.count k =
      if k = i ∨ k = j then 2 - (if c.index = k then 1 else 0) else 0 := by
    have eq := counts k
    rw [split] at eq
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, beq_iff_eq] at eq
    change (capIndices base (back ++ front)).count k = _
    rw [count_capIndices base (back ++ front) k (fun d hd same => by simpa [same] using tail_signs d hd)]
    simp only [List.map_append, List.count_append]
    split <;> omega
  have members (k : Fin 4) (has : k ∈ rest) : k = i ∨ k = j := by
    have positive := List.count_pos_iff.mpr has
    rw [count_rest] at positive
    by_cases h : k = i ∨ k = j
    · exact h
    · simp [h] at positive
  have relocate (row : Fin 4 × Routing) {normal : List (Fin 4)} (perm : rest.Perm normal) :
      componentCount (row :: rest.map cap) = componentCount (row :: normal.map cap) :=
    permute_distant_caps [row] perm (distant_of_pair i j apart rest members)
  have atC := signs c (by rw [split]; simp)
  have ne : i ≠ j := by
    intro same
    subst j
    omega
  have grouped : rest.Perm (List.replicate (rest.count i) i ++ List.replicate (rest.count j) j) := by
    apply List.perm_iff_count.mpr
    intro k
    by_cases ki : k = i
    · subst k
      simp [List.count_append, List.count_replicate, Ne.symm ne]
    by_cases kj : k = j
    · subst k
      simp [List.count_append, List.count_replicate, ne]
    · have zero : rest.count k = 0 := List.count_eq_zero.mpr (fun has => (members k has).elim ki kj)
      simp [zero, List.count_append, List.count_replicate, Ne.symm ki, Ne.symm kj]
  change componentCount (smoothingRow (!base) c :: rest.map cap) <
    componentCount (smoothingRow base c :: rest.map cap)
  obtain ⟨both,justJ,swapped,justI,added⟩ := normalized_counts i j apart
  by_cases ci : c.index = i
  · have normal : rest.Perm [i,j,j] := by
      simpa [count_rest, ci, ne, List.replicate_succ] using grouped
    obtain ⟨before,after⟩ := smoothingRow_same base c (atC.mpr (.inl ci))
    rw [before, after, relocate _ normal, relocate _ normal, ci,
      SmoothingBlockReduction.componentCount_vertical_cons]
    simpa only [List.map_cons, List.map_nil, justJ, both] using (show 4 < 5 by decide)
  by_cases cj : c.index = j
  · have normal : rest.Perm [i,i,j] := by
      simpa [count_rest, cj, Ne.symm ne, List.replicate_succ] using grouped
    obtain ⟨before,after⟩ := smoothingRow_same base c (atC.mpr (.inr cj))
    rw [before, after, relocate _ normal, relocate _ normal, cj,
      SmoothingBlockReduction.componentCount_vertical_cons]
    simpa only [List.map_cons, List.map_nil, justI, swapped] using (show 4 < 5 by decide)
  · have normal : rest.Perm [i,i,j,j] := by
      simpa [count_rest, ci, cj, List.replicate_succ] using grouped
    obtain ⟨before,after⟩ := smoothingRow_other base c (fun h => (atC.mp h).elim ci cj)
    rw [before, after, relocate _ normal, relocate _ normal,
      SmoothingBlockReduction.componentCount_vertical_cons]
    simpa only [List.map_cons, List.map_nil, added c.index ci cj, both] using (show 4 < 5 by decide)

private theorem counts_of_doubled_indices :
    ∀ k : Fin 4, ([0,0,1,1,2,2,3,3] : List (Fin 4)).count k = 2 := by decide +kernel

private theorem signs_have_zero_writhe (w : BraidWord 4) (left right : Sign)
    (counts : ∀ k : Fin 4, (w.map Crossing.index).count k = 2)
    (profile : ∀ c ∈ w, c.sign = fiveStrandSign left right c.index.val) : writhe w = 0 := by
  have perm : (w.map Crossing.index).Perm [0,0,1,1,2,2,3,3] :=
    List.perm_iff_count.mpr (fun k => (counts k).trans (counts_of_doubled_indices k).symm)
  let weight (i : Fin 4) : Int := (fiveStrandSign left right i.val).exponent
  have eq : w.map (fun c => c.sign.exponent) = (w.map Crossing.index).map weight := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact congrArg Sign.exponent (profile c hc)
  unfold writhe
  rw [eq, List.sum_eq_foldr, (perm.map weight).foldr_eq' (fun a _ b _ c => by omega)]
  cases left <;> cases right <;> decide +kernel

/-- None of the surviving homogeneous five-strand sign profiles with
all generator counts two has unit Jones polynomial. -/
theorem five_strand_profiles_ne_one (w : BraidWord 4) (length : w.length = 8)
    (counts : ∀ k : Fin 4, (w.map Crossing.index).count k = 2)
    (left right : Sign) (profile : ∀ c ∈ w, c.sign = fiveStrandSign left right c.index.val) :
    jonesCoefficient ⟨4,w⟩ ≠ oneCoefficient := by
  obtain ⟨base,i,j,apart,signs⟩ := profile_distant_sign left right
  have adequate := corner_adequate base w i j apart counts (fun c hc => by rw [profile c hc, signs])
  exact jones_ne_one_of_writhe_zero_of_adequate ⟨4,w⟩
    (by change 0 < w.length; omega) (signs_have_zero_writhe w left right counts profile) adequate

open SingletonCut

/-- At crossing excess at most four, the only remaining detection
problem is the seven-crossing four-strand family. -/
theorem detects_four_excess_iff_four_strands :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      b.word.length ≤ b.gaps+4 → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      b.gaps = 3 → fourExcessCore b → IsUnknot b) := by
  rw [detects_signed_four_excess_iff]
  constructor
  · intro detect b knot unit gaps shape
    exact detect b knot unit ⟨shape,fun h => by omega⟩
  · intro detect b knot unit ⟨shape,signed⟩
    rcases shape with four | ⟨gaps,length,counts⟩
    · exact detect b knot unit four.1 (.inl four)
    obtain ⟨left,right,profile⟩ := signed gaps
    obtain ⟨n,w⟩ := b
    change n = 4 at gaps
    subst n
    exact False.elim (five_strand_profiles_ne_one w length counts left right profile unit)

end Jones.BoundaryDouble
