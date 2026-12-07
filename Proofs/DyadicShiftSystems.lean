import Init.Data.Dyadic.Basic
import Proofs.SparseLaurentMergeSystems

/-!
For a vanishing sum of shifted dyadics, the least power of two among
the nonzero terms must be attained twice. Merging at such a pair
preserves the evaluation and removes one term.
-/

namespace Jones.DyadicShift

open SparseLaurent Lean.Grind

/-- A fixed dyadic scalar multiplied by a power of two of variable exponent. -/
structure Term (ι : Type) where
  index : ι
  scalar : Dyadic

private def oddPart : Dyadic → Int
  | .zero => 0
  | .ofOdd n _ _ => n

private def precision (t : Term ι) : Int := t.scalar.precision.getD 0

private def order (shifts : ι → Int) (t : Term ι) : Int := shifts t.index - precision t

private def termValue (shifts : ι → Int) (t : Term ι) : Rat :=
  t.scalar.toRat * (2 : Rat) ^ shifts t.index

/-- Evaluate the sum at the indicated integer shifts. -/
def value (terms : List (Term ι)) (shifts : ι → Int) : Rat :=
  (terms.map (termValue shifts)).sum

theorem value_intCoefficients (labels : List ι) (coefficients : ι → Int) (shifts : ι → Int) :
    value (labels.map fun i => ⟨i,(coefficients i : Dyadic)⟩) shifts =
      (labels.map fun i => (coefficients i : Rat) * (2 : Rat)^shifts i).sum := by
  rw [value,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,termValue,Dyadic.toRat_intCast]

private theorem two_ne_zero : (2 : Rat) ≠ 0 := by decide

private theorem termValue_eq (shifts : ι → Int) (t : Term ι) :
    termValue shifts t = (oddPart t.scalar : Rat) * (2 : Rat) ^ order shifts t := by
  obtain ⟨index,scalar⟩ := t
  cases scalar with
  | zero => simp [termValue,oddPart,Dyadic.toRat]
  | ofOdd n k h =>
    simp only [termValue, Dyadic.toRat_ofOdd_eq_mul_two_pow, oddPart, order, precision, Dyadic.precision,
      Option.getD_some, Rat.mul_assoc, ← Rat.zpow_add two_ne_zero]
    rw [show -k + shifts index = shifts index - k by omega]

private theorem oddPart_odd (scalar : Dyadic) (nonzero : scalar ≠ 0) : oddPart scalar % 2 = 1 := by
  cases scalar with
  | zero => exact (nonzero rfl).elim
  | ofOdd n k h => exact h

private theorem value_perm {s t : List (Term ι)} (h : s.Perm t) (shifts : ι → Int) :
    value s shifts = value t shifts := by
  unfold value
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap a b ts => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

private def live (terms : List (Term ι)) : List (Term ι) :=
  terms.filter fun t => decide (t.scalar ≠ 0)

private theorem live_value (terms : List (Term ι)) (shifts : ι → Int) :
    value (live terms) shifts = value terms shifts := by
  induction terms with
  | nil => rfl
  | cons a rest ih =>
    by_cases zero : a.scalar = 0
    · have dead : decide (a.scalar ≠ 0) = false := by simp [zero]
      have deadValue : termValue shifts a = 0 := by
        rw [termValue,zero]
        exact Rat.zero_mul _
      simpa only [live, List.filter_cons, dead, Bool.false_eq_true, ite_false, value,
        List.map_cons, List.sum_cons, deadValue, Rat.zero_add] using ih
    · have here : decide (a.scalar ≠ 0) = true := decide_eq_true zero
      simpa only [live, List.filter_cons, here, ite_true, value,
        List.map_cons, List.sum_cons] using congrArg (termValue shifts a + ·) ih

private def mergeEquation (first second : Term ι) : ShiftEquation ι :=
  ⟨first.index,second.index,precision second - precision first⟩

private theorem mergeEquation_iff (first second : Term ι) (shifts : ι → Int) :
    (mergeEquation first second).Holds shifts ↔ order shifts first = order shifts second := by
  unfold mergeEquation ShiftEquation.Holds order
  dsimp only
  omega

private def merge (first second : Term ι) : Term ι :=
  ⟨first.index,Dyadic.ofIntWithPrec (oddPart first.scalar + oddPart second.scalar) (precision first)⟩

private theorem merge_value (first second : Term ι) (rest : List (Term ι)) (shifts : ι → Int)
    (h : (mergeEquation first second).Holds shifts) :
    value (merge first second :: rest) shifts = value (first :: second :: rest) shifts := by
  have orderEq := (mergeEquation_iff first second shifts).mp h
  simp only [value,List.map_cons,List.sum_cons,termValue_eq shifts first,termValue_eq shifts second,← orderEq]
  simp only [termValue,merge,Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,Rat.intCast_add,Rat.mul_assoc,
    ← Rat.zpow_add two_ne_zero,order]
  rw [show -precision first + shifts first.index = shifts first.index - precision first by omega]
  grind

private def integerAtOrder (shifts : ι → Int) (level : Int) (t : Term ι) : Int :=
  oddPart t.scalar * (2 : Int) ^ (order shifts t - level).toNat

private theorem sum_at_order (terms : List (Term ι)) (shifts : ι → Int) (level : Int)
    (lower : ∀ t ∈ terms, level ≤ order shifts t) :
    value terms shifts * (2 : Rat)^(-level) =
      ((terms.map (integerAtOrder shifts level)).sum : Rat) := by
  induction terms with
  | nil => simp [value,Rat.zero_mul]
  | cons t rest ih =>
    have bound := lower t List.mem_cons_self
    have tail := ih (fun u mem => lower u (List.mem_cons_of_mem _ mem))
    have head : termValue shifts t * (2 : Rat)^(-level) = (integerAtOrder shifts level t : Rat) := by
      rw [termValue_eq, Rat.mul_assoc, ← Rat.zpow_add two_ne_zero]
      unfold integerAtOrder
      rw [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat, ← Rat.zpow_natCast,
        show ((order shifts t - level).toNat : Int) = order shifts t + -level by omega]
    simp only [value,List.map_cons,List.sum_cons,Rat.intCast_add] at tail ⊢
    grind

private theorem even_above_order (t : Term ι) (shifts : ι → Int) (level : Int)
    (above : level < order shifts t) : integerAtOrder shifts level t % 2 = 0 := by
  have positive : 0 < (order shifts t - level).toNat := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [integerAtOrder,hn,Int.pow_succ,← Int.mul_assoc,Int.mul_emod_left]

private theorem sum_even_above_order (terms : List (Term ι)) (shifts : ι → Int) (level : Int)
    (above : ∀ t ∈ terms, level < order shifts t) :
    (terms.map (integerAtOrder shifts level)).sum % 2 = 0 := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    have head := even_above_order t shifts level (above t List.mem_cons_self)
    have tail := ih (fun u mem => above u (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem matching_orders (terms : List (Term ι)) (shifts : ι → Int) (nonempty : terms ≠ [])
    (nonzero : ∀ t ∈ terms, t.scalar ≠ 0) (zero : value terms shifts = 0) :
    ∃ first ∈ picks terms, ∃ second ∈ picks first.2, (mergeEquation first.1 second.1).Holds shifts := by
  let keys := terms.map (order shifts)
  have nonemptyKeys : keys ≠ [] := by simpa [keys] using nonempty
  let level := keys.min nonemptyKeys
  obtain ⟨first, mem, atLevel⟩ := List.mem_map.mp (List.min_mem nonemptyKeys)
  change order shifts first = level at atLevel
  obtain ⟨rest,picked⟩ := mem_picks mem
  have perm := picks_perm picked
  have lower (t : Term ι) (member : t ∈ first :: rest) : level ≤ order shifts t :=
    List.min_le_of_mem (List.mem_map_of_mem (perm.mem_iff.mp member))
  by_cases partner : ∃ t ∈ rest, order shifts t = level
  · obtain ⟨second,memSecond,same⟩ := partner
    obtain ⟨other,pickedSecond⟩ := mem_picks memSecond
    exact ⟨(first,rest),picked,(second,other),pickedSecond,
      (mergeEquation_iff first second shifts).mpr (atLevel.trans same.symm)⟩
  · exfalso
    have above (t : Term ι) (mt : t ∈ rest) : level < order shifts t := by
      have lo := lower t (List.mem_cons_of_mem _ mt)
      have ne : order shifts t ≠ level := fun eq => partner ⟨t,mt,eq⟩
      omega
    have even := sum_even_above_order rest shifts level above
    have odd := oddPart_odd first.scalar (nonzero first mem)
    have sum := sum_at_order (first :: rest) shifts level lower
    rw [value_perm perm shifts,zero,Rat.zero_mul] at sum
    have intZero : ((first :: rest).map (integerAtOrder shifts level)).sum = 0 := by
      apply Rat.intCast_inj.mp
      simpa only [Rat.intCast_zero] using sum.symm
    have head : integerAtOrder shifts level first = oddPart first.scalar := by
      simp only [integerAtOrder, atLevel, Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
    rw [List.map_cons,List.sum_cons,head] at intZero
    omega

private theorem ordered_matching_orders (rank : ι → Nat) (terms : List (Term ι))
    (shifts : ι → Int) (nonempty : terms ≠ []) (nonzero : ∀ t ∈ terms, t.scalar ≠ 0)
    (zero : value terms shifts = 0) :
    ∃ first ∈ picks terms, ∃ second ∈ picks first.2,
      rank first.1.index ≤ rank second.1.index ∧ (mergeEquation first.1 second.1).Holds shifts := by
  obtain ⟨⟨first,rest⟩,picked,⟨second,others⟩,pickedSecond,agree⟩ :=
    matching_orders terms shifts nonempty nonzero zero
  by_cases rankOrder : rank first.index ≤ rank second.index
  · exact ⟨(first,rest),picked,(second,others),pickedSecond,rankOrder,agree⟩
  · have firstPerm := picks_perm picked
    have secondPerm := picks_perm pickedSecond
    have firstIn : first ∈ terms := firstPerm.mem_iff.mp List.mem_cons_self
    have secondIn : second ∈ terms :=
      firstPerm.mem_iff.mp (List.mem_cons_of_mem _ (secondPerm.mem_iff.mp List.mem_cons_self))
    obtain ⟨rest',picked'⟩ := mem_picks secondIn
    have included : first ∈ rest' := by
      rcases List.mem_cons.mp ((picks_perm picked').mem_iff.mpr firstIn) with same | remain
      · exact False.elim (rankOrder (by simp [same]))
      · exact remain
    obtain ⟨others',pickedSecond'⟩ := mem_picks included
    refine ⟨(second,rest'),picked',(first,others'),pickedSecond',by dsimp only; omega,?_⟩
    exact (mergeEquation_iff second first shifts).mpr ((mergeEquation_iff first second shifts).mp agree).symm

private abbrev MergeChoice (ι : Type) := Term ι × Term ι × List (Term ι)

private def mergeChoices (rank : ι → Nat) (terms : List (Term ι)) : List (MergeChoice ι) :=
  (picks terms).flatMap fun (first,rest) =>
    ((picks rest).filter fun (second,_) => decide (rank first.index ≤ rank second.index)).map
      fun (second,others) => (first,second,others)

private theorem mem_mergeChoices {rank : ι → Nat} {terms : List (Term ι)}
    {first second : Term ι} {others : List (Term ι)} :
    (first,second,others) ∈ mergeChoices rank terms ↔
      ∃ rest, (first,rest) ∈ picks terms ∧ (second,others) ∈ picks rest ∧ rank first.index ≤ rank second.index := by
  simp only [mergeChoices, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,rest⟩,picked,⟨⟨q,tail⟩,⟨selected,ordered⟩,eq⟩⟩
    change (p,q,tail) = (first,second,others) at eq
    cases eq
    exact ⟨rest,picked,selected,ordered⟩
  · rintro ⟨rest,picked,selected,ordered⟩
    exact ⟨(first,rest),picked,(second,others),⟨selected,ordered⟩,rfl⟩

private def choiceEquation (choice : MergeChoice ι) : ShiftEquation ι :=
  mergeEquation choice.1 choice.2.1

private def selectChoices (implied : ShiftEquation ι → Bool) (choices : List (MergeChoice ι)) :
    List (MergeChoice ι) :=
  match choices.find? (fun choice => implied (choiceEquation choice)) with
  | none => choices
  | some choice => [choice]

private theorem selectChoices_subset (implied : ShiftEquation ι → Bool) (choices : List (MergeChoice ι)) :
    selectChoices implied choices ⊆ choices := by
  intro choice member
  unfold selectChoices at member
  split at member
  · exact member
  · rename_i selected found
    have eq := List.mem_singleton.mp member
    rw [eq]
    exact List.mem_of_find?_eq_some found

private theorem selectChoices_has_holds (implied : ShiftEquation ι → Bool)
    (choices : List (MergeChoice ι)) (shifts : ι → Int)
    (sound : ∀ eq, implied eq = true → eq.Holds shifts)
    (found : ∃ choice ∈ choices, (choiceEquation choice).Holds shifts) :
    ∃ choice ∈ selectChoices implied choices, (choiceEquation choice).Holds shifts := by
  unfold selectChoices
  split
  · exact found
  · rename_i selected found
    have tested := List.find?_some (p := fun choice => implied (choiceEquation choice)) found
    exact ⟨selected,List.mem_singleton_self _,sound _ tested⟩

/-- Enumerate systems of shift equations whose solutions make the evaluated
dyadic sum vanish. A merge consumes one unit of fuel. -/
def zeroSystemsWith (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool) :
    Nat → List (ShiftEquation ι) → List (Term ι) → List (List (ShiftEquation ι))
  | fuel,equations,terms =>
    let active := live terms
    if active.isEmpty then [equations]
    else match fuel with
    | 0 => []
    | fuel+1 =>
      (selectChoices (implied equations) (mergeChoices rank active)).flatMap fun (first,second,others) =>
        let next := mergeEquation first second :: equations
        if keep next then zeroSystemsWith rank keep implied fuel next (merge first second :: others) else []

theorem zeroSystemsWith_subset (rank : ι → Nat) (keep keep' : List (ShiftEquation ι) → Bool)
    (weaker : ∀ eqs, keep eqs = true → keep' eqs = true)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (Term ι)) :
    zeroSystemsWith rank keep implied fuel equations terms ⊆ zeroSystemsWith rank keep' implied fuel equations terms := by
  intro result included
  induction fuel generalizing equations terms with
  | zero => simpa only [zeroSystemsWith] using included
  | succ fuel ih =>
    by_cases empty : (live terms).isEmpty = true
    · simpa only [zeroSystemsWith,ite_eq_left empty] using included
    · simp only [zeroSystemsWith,ite_eq_right empty,List.mem_flatMap] at included ⊢
      obtain ⟨⟨first,second,others⟩,member,included⟩ := included
      refine ⟨(first,second,others),member,?_⟩
      split at included
      · rename_i retained
        rw [ite_eq_left (weaker _ retained)]
        exact ih _ _ included
      · simp at included

private theorem active_length {terms : List (Term ι)} {first second : Term ι} {rest others : List (Term ι)}
    (p : (first,rest) ∈ picks (live terms)) (q : (second,others) ∈ picks rest) :
    others.length + 2 ≤ terms.length := by
  have a := (picks_perm p).length_eq
  have b := (picks_perm q).length_eq
  have c := List.length_filter_le (fun t => decide (t.scalar ≠ 0)) terms
  simp only [List.length_cons] at a b
  unfold live at a
  omega

/-- The solver exactly characterizes the zeros of the dyadic sum when
its pruning and implication tests preserve the assignments under study. -/
theorem zeroSystemsWith_iff (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool) (shifts : ι → Int)
    (keep_sound : ∀ eqs, (∀ eq ∈ eqs, eq.Holds shifts) → keep eqs = true)
    (implied_sound : ∀ eqs, (∀ eq ∈ eqs, eq.Holds shifts) →
      ∀ eq, implied eqs eq = true → eq.Holds shifts)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (Term ι))
    (enough : terms.length ≤ fuel) :
    (∃ eqs ∈ zeroSystemsWith rank keep implied fuel equations terms, ∀ eq ∈ eqs, eq.Holds shifts) ↔
      (∀ eq ∈ equations, eq.Holds shifts) ∧ value terms shifts = 0 := by
  induction fuel generalizing equations terms with
  | zero =>
    have empty : terms = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,zeroSystemsWith,live,value]
  | succ fuel ih =>
    by_cases empty : (live terms).isEmpty = true
    · have nil : live terms = [] := List.isEmpty_iff.mp empty
      have zero : value terms shifts = 0 := (live_value terms shifts).symm.trans (by simp [nil,value])
      simp [zeroSystemsWith,empty,zero]
    · have nonempty : live terms ≠ [] := fun h => empty (by simp [h])
      have nonzero (term : Term ι) (member : term ∈ live terms) : term.scalar ≠ 0 :=
        of_decide_eq_true (List.mem_filter.mp member).2
      simp only [zeroSystemsWith,ite_eq_right empty,List.mem_flatMap]
      constructor
      · rintro ⟨eqs,⟨⟨first,second,others⟩,member,included⟩,holds⟩
        obtain ⟨rest,firstPicked,secondPicked,_⟩ := mem_mergeChoices.mp (selectChoices_subset _ _ member)
        split at included
        · have enough' : (merge first second :: others).length ≤ fuel := by
            have size := active_length firstPicked secondPicked
            simp only [List.length_cons]
            omega
          obtain ⟨constraintsHold, vanish⟩ := (ih _ _ enough').mp ⟨eqs,included,holds⟩
          refine ⟨fun eq mem => constraintsHold eq (List.mem_cons_of_mem _ mem),?_⟩
          have mergedEq := constraintsHold _ List.mem_cons_self
          have reorder := ((picks_perm secondPicked).cons first).trans (picks_perm firstPicked)
          rw [← live_value terms shifts, ← value_perm reorder shifts, ← merge_value first second others shifts mergedEq]
          exact vanish
        · simp at included
      · rintro ⟨holds,vanish⟩
        have someChoice : ∃ choice ∈ mergeChoices rank (live terms), (choiceEquation choice).Holds shifts := by
          obtain ⟨⟨first,rest⟩,firstPicked,⟨second,others⟩,secondPicked,ordered,agrees⟩ :=
            ordered_matching_orders rank (live terms) shifts nonempty nonzero
              ((live_value terms shifts).trans vanish)
          exact ⟨(first,second,others),mem_mergeChoices.mpr ⟨rest,firstPicked,secondPicked,ordered⟩,agrees⟩
        obtain ⟨⟨first,second,others⟩,member,agree⟩ :=
          selectChoices_has_holds (implied equations) _ shifts (implied_sound equations holds) someChoice
        obtain ⟨rest,firstPicked,secondPicked,_⟩ := mem_mergeChoices.mp (selectChoices_subset _ _ member)
        have enough' : (merge first second :: others).length ≤ fuel := by
          have size := active_length firstPicked secondPicked
          simp only [List.length_cons]
          omega
        have nextHolds : ∀ eq ∈ mergeEquation first second :: equations, eq.Holds shifts := by
          intro eq mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact agree
          · exact holds eq mem
        have nextVanish : value (merge first second :: others) shifts = 0 := by
          have reorder := ((picks_perm secondPicked).cons first).trans (picks_perm firstPicked)
          rw [merge_value first second others shifts agree,value_perm reorder shifts,live_value]
          exact vanish
        obtain ⟨eqs,included,allHold⟩ := (ih _ _ enough').mpr ⟨nextHolds,nextVanish⟩
        refine ⟨eqs,⟨(first,second,others),member,?_⟩,allHold⟩
        simpa only [ite_eq_left (keep_sound _ nextHolds)] using included

/-- Test for a surviving system, stopping at the first successful branch. -/
def hasZeroSystemWith (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool) :
    Nat → List (ShiftEquation ι) → List (Term ι) → Bool
  | fuel,equations,terms =>
    let active := live terms
    if active.isEmpty then true
    else match fuel with
    | 0 => false
    | fuel+1 =>
      (selectChoices (implied equations) (mergeChoices rank active)).any fun (first,second,others) =>
        let next := mergeEquation first second :: equations
        keep next && hasZeroSystemWith rank keep implied fuel next (merge first second :: others)

theorem hasZeroSystemWith_iff (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (Term ι)) :
    hasZeroSystemWith rank keep implied fuel equations terms = true ↔
      ∃ result, result ∈ zeroSystemsWith rank keep implied fuel equations terms := by
  induction fuel generalizing equations terms with
  | zero =>
    by_cases empty : (live terms).isEmpty = true <;> simp [hasZeroSystemWith,zeroSystemsWith,empty]
  | succ fuel ih =>
    by_cases empty : (live terms).isEmpty = true
    · simp [hasZeroSystemWith,zeroSystemsWith,empty]
    · simp only [hasZeroSystemWith,zeroSystemsWith,ite_eq_right empty,List.any_eq_true,
        Bool.and_eq_true,List.mem_flatMap]
      constructor
      · rintro ⟨⟨first,second,others⟩,member,retained,found⟩
        obtain ⟨result,contained⟩ := (ih _ _).mp found
        exact ⟨result,⟨first,second,others⟩,member,by simpa only [ite_eq_left retained] using contained⟩
      · rintro ⟨result,⟨first,second,others⟩,member,contained⟩
        dsimp only at contained
        split at contained
        · rename_i retained
          exact ⟨(first,second,others),member,retained,(ih _ _).mpr ⟨result,contained⟩⟩
        · simp at contained

end Jones.DyadicShift
