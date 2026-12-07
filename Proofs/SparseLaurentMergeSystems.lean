import Proofs.SparseLaurentShiftPatterns

/-! Resolve a shifted Laurent sum into a finite union of systems of
shift equations. In a vanishing sum, two least degrees must agree.
Merging their polynomials under that equation removes one summand. -/

namespace Jones.SparseLaurent

/-- A fixed polynomial and the index of its variable shift. -/
structure ShiftedSummand (ι : Type) where
  index : ι
  polynomial : Polynomial

/-- An equation giving the shift of one summand relative to another. -/
structure ShiftEquation (ι : Type) where
  left : ι
  right : ι
  offset : Int

def ShiftEquation.Holds {ι : Type} (eq : ShiftEquation ι) (shifts : ι → Int) : Prop :=
  shifts eq.right = shifts eq.left + eq.offset

def summandCoefficient {ι : Type} (terms : List (ShiftedSummand ι)) (shifts : ι → Int)
    (degree : Int) : Int :=
  (terms.map fun term => coefficient term.polynomial (degree - shifts term.index)).sum

private def degrees (poly : Polynomial) : List Int :=
  (poly.map Prod.fst).filter fun degree => coefficient poly degree != 0

private def lowest (poly : Polynomial) : Option Int :=
  match poly with
  | [] => none
  | (degree, value) :: tail =>
    if value != 0 && tail.all (fun term => decide (degree < term.1)) then some degree
    else (degrees poly).min?

private theorem mem_degrees {poly : Polynomial} {degree : Int} :
    degree ∈ degrees poly ↔ coefficient poly degree ≠ 0 := by
  simp only [degrees, List.mem_filter, bne_iff_ne, and_iff_right_iff_imp]
  intro nonzero
  apply Classical.byContradiction
  exact fun absent => nonzero (coefficient_eq_zero_of_absent _ _ absent)

private theorem lowest_eq_min (poly : Polynomial) : lowest poly = (degrees poly).min? := by
  cases poly with
  | nil => rfl
  | cons term tail =>
    rcases term with ⟨degree,value⟩
    change (if value != 0 && tail.all (fun term => decide (degree < term.1)) then some degree
      else (degrees ((degree,value)::tail)).min?) = (degrees ((degree,value)::tail)).min?
    split
    · rename_i check
      simp only [Bool.and_eq_true] at check
      obtain ⟨nonzero, after⟩ := check
      have later (t : Int × Int) (mem : t ∈ tail) : degree < t.1 :=
        of_decide_eq_true (List.all_eq_true.mp after t mem)
      have absent : degree ∉ tail.map Prod.fst := by
        intro mem
        obtain ⟨t,member,same⟩ := List.mem_map.mp mem
        exact (Int.lt_irrefl _) (by simpa only [same] using later t member)
      symm
      apply List.min?_eq_some_iff.mpr
      constructor
      · apply mem_degrees.mpr
        change (if degree = degree then value else 0) + coefficient tail degree ≠ 0
        rw [ite_eq_left rfl, coefficient_eq_zero_of_absent _ _ absent, Int.add_zero]
        exact bne_iff_ne.mp nonzero
      · intro key member
        have keyMem : key ∈ ((degree,value)::tail : Polynomial).map Prod.fst :=
          (List.mem_filter.mp member).1
        change key ∈ degree :: tail.map Prod.fst at keyMem
        rcases List.mem_cons.mp keyMem with same | tailMem
        · omega
        · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp tailMem
          exact Int.le_of_lt (later t mem)
    · rfl

private theorem lowest_spec {poly : Polynomial} {degree : Int} (low : lowest poly = some degree) :
    coefficient poly degree ≠ 0 ∧ ∀ e < degree, coefficient poly e = 0 := by
  rw [lowest_eq_min] at low
  obtain ⟨mem, least⟩ := List.min?_eq_some_iff.mp low
  refine ⟨mem_degrees.mp mem, ?_⟩
  intro e below
  apply Classical.byContradiction
  intro nonzero
  exact (Int.not_le.mpr below) (least _ (mem_degrees.mpr nonzero))

private theorem zero_of_lowest_none {poly : Polynomial} (empty : lowest poly = none) (degree : Int) :
    coefficient poly degree = 0 := by
  rw [lowest_eq_min] at empty
  have none : degrees poly = [] := List.min?_eq_none_iff.mp empty
  apply Classical.byContradiction
  intro nonzero
  have h := mem_degrees.mpr nonzero
  rw [none] at h
  exact List.not_mem_nil h

private def live {ι : Type} (terms : List (ShiftedSummand ι)) : List (ShiftedSummand ι) :=
  terms.filter fun term => (lowest term.polynomial).isSome

private theorem live_coefficient {ι : Type} (terms : List (ShiftedSummand ι))
    (shifts : ι → Int) (degree : Int) :
    summandCoefficient (live terms) shifts degree = summandCoefficient terms shifts degree := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    cases h : lowest term.polynomial with
    | none =>
      simpa only [live, List.filter_cons, h, Option.isSome_none, Bool.false_eq_true, ite_false, summandCoefficient,
        List.map_cons, List.sum_cons, zero_of_lowest_none h, Int.zero_add] using ih
    | some e =>
      simpa only [live, List.filter_cons, h, Option.isSome_some, ite_true, summandCoefficient,
        List.map_cons, List.sum_cons] using
        congrArg (coefficient term.polynomial (degree - shifts term.index) + ·) ih

/-- Pick one entry, keeping the order of the remaining entries. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | first :: rest =>
    (first, rest) :: (picks rest).map fun (term, tail) => (term, first :: tail)

theorem picks_perm {α : Type} {terms : List α} {term : α} {rest : List α}
    (mem : (term,rest) ∈ picks terms) : (term::rest).Perm terms := by
  induction terms generalizing rest with
  | nil => simp [picks] at mem
  | cons a terms ih =>
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.mem_map] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨⟨x,xs⟩, included, eq⟩
    · exact .refl _
    · obtain ⟨rfl,rfl⟩ := eq
      exact (List.Perm.swap a x xs).trans (.cons a (ih included))

theorem mem_picks {α : Type} {terms : List α} {term : α} (member : term ∈ terms) :
    ∃ rest, (term,rest) ∈ picks terms := by
  induction terms with
  | nil => simp at member
  | cons a ts ih =>
    rcases List.mem_cons.mp member with rfl | mem
    · exact ⟨ts, List.mem_cons_self⟩
    · obtain ⟨rest, picked⟩ := ih mem
      exact ⟨a::rest, List.mem_cons_of_mem _ (List.mem_map_of_mem picked)⟩

private theorem coefficient_perm {ι : Type} {p q : List (ShiftedSummand ι)}
    (perm : p.Perm q) (shifts : ι → Int) (degree : Int) :
    summandCoefficient p shifts degree = summandCoefficient q shifts degree := by
  rw [summandCoefficient, summandCoefficient, List.sum_eq_foldr, List.sum_eq_foldr]
  exact (perm.map _).foldr_eq' (fun a _ b _ c => Int.add_left_comm b a c) 0

private def mergeEquation {ι : Type} (first second : ShiftedSummand ι) : ShiftEquation ι :=
  ⟨first.index, second.index, (lowest first.polynomial).getD 0 - (lowest second.polynomial).getD 0⟩

private def merged {ι : Type} (first second : ShiftedSummand ι) : ShiftedSummand ι :=
  ⟨first.index, addShift first.polynomial second.polynomial (mergeEquation first second).offset 1⟩

private theorem merged_coefficient {ι : Type} (first second : ShiftedSummand ι)
    (rest : List (ShiftedSummand ι)) (shifts : ι → Int) (degree : Int)
    (h : (mergeEquation first second).Holds shifts) :
    summandCoefficient (merged first second :: rest) shifts degree =
      summandCoefficient (first :: second :: rest) shifts degree := by
  simp only [summandCoefficient, List.map_cons, List.sum_cons, merged, coefficient_addShift, Int.one_mul]
  have same : degree - shifts first.index - (mergeEquation first second).offset =
      degree - shifts second.index := by
    change shifts second.index = shifts first.index + (mergeEquation first second).offset at h
    omega
  rw [same, Int.add_assoc]

private def shiftedLowest {ι : Type} (shifts : ι → Int) (term : ShiftedSummand ι) : Int :=
  shifts term.index + (lowest term.polynomial).getD 0

private theorem below_shiftedLowest {ι : Type} (shifts : ι → Int) (term : ShiftedSummand ι)
    (degree : Int) (below : degree < shiftedLowest shifts term) :
    coefficient term.polynomial (degree - shifts term.index) = 0 := by
  cases h : lowest term.polynomial with
  | none => exact zero_of_lowest_none h _
  | some e =>
    apply (lowest_spec h).2
    simp only [shiftedLowest, h, Option.getD_some] at below
    omega

private theorem matching_leads {ι : Type} (terms : List (ShiftedSummand ι)) (shifts : ι → Int)
    (nonempty : terms ≠ []) (leading : ∀ term ∈ terms, (lowest term.polynomial).isSome = true)
    (vanishes : ∀ e, summandCoefficient terms shifts e = 0) :
    ∃ first ∈ picks terms, ∃ second ∈ picks first.2, (mergeEquation first.1 second.1).Holds shifts := by
  let keys := terms.map (shiftedLowest shifts)
  have nonemptyKeys : keys ≠ [] := by simpa [keys] using nonempty
  let degree := keys.min nonemptyKeys
  obtain ⟨first, mem, atDegree⟩ := List.mem_map.mp (List.min_mem nonemptyKeys)
  obtain ⟨rest, picked⟩ := mem_picks mem
  have perm := picks_perm picked
  have minRest (term : ShiftedSummand ι) (member : term ∈ rest) :
      degree ≤ shiftedLowest shifts term :=
    List.min_le_of_mem (List.mem_map_of_mem (perm.mem_iff.mp (List.mem_cons_of_mem _ member)))
  by_cases partner : ∃ term ∈ rest, shiftedLowest shifts term = degree
  · obtain ⟨second, included, same⟩ := partner
    obtain ⟨others, pickedSecond⟩ := mem_picks included
    refine ⟨(first,rest), picked, (second,others), pickedSecond, ?_⟩
    simp only [shiftedLowest] at atDegree same
    change shifts second.index = shifts first.index +
      ((lowest first.polynomial).getD 0 - (lowest second.polynomial).getD 0)
    omega
  · exfalso
    have nonzero : coefficient first.polynomial (degree - shifts first.index) ≠ 0 := by
      have lead := leading first mem
      obtain ⟨n,h⟩ := Option.isSome_iff_exists.mp lead
      have localDegree : degree - shifts first.index = n := by
        simp only [shiftedLowest, h, Option.getD_some] at atDegree
        omega
      rw [localDegree]
      exact (lowest_spec h).1
    have zeroRest : summandCoefficient rest shifts degree = 0 := by
      have zero (term : ShiftedSummand ι) (member : term ∈ rest) :
          coefficient term.polynomial (degree - shifts term.index) = 0 := by
        apply below_shiftedLowest
        have lower := minRest term member
        have different : degree ≠ shiftedLowest shifts term :=
          fun eq => partner ⟨term,member,eq.symm⟩
        omega
      simp only [summandCoefficient]
      rw [List.map_congr_left (g := fun _ => (0 : Int)) zero,
        List.map_const', List.sum_replicate_int, Int.mul_zero]
    have zero := (coefficient_perm perm shifts degree).trans (vanishes degree)
    change coefficient first.polynomial (degree - shifts first.index) +
      summandCoefficient rest shifts degree = 0 at zero
    rw [zeroRest, Int.add_zero] at zero
    exact nonzero zero

private theorem ordered_matching_leads {ι : Type} (rank : ι → Nat)
    (terms : List (ShiftedSummand ι)) (shifts : ι → Int)
    (nonempty : terms ≠ []) (leading : ∀ term ∈ terms, (lowest term.polynomial).isSome = true)
    (vanishes : ∀ e, summandCoefficient terms shifts e = 0) :
    ∃ first ∈ picks terms, ∃ second ∈ picks first.2,
      rank first.1.index ≤ rank second.1.index ∧ (mergeEquation first.1 second.1).Holds shifts := by
  obtain ⟨⟨first,rest⟩, firstPicked, ⟨second,others⟩, secondPicked, agrees⟩ :=
    matching_leads terms shifts nonempty leading vanishes
  by_cases order : rank first.index ≤ rank second.index
  · exact ⟨(first,rest), firstPicked, (second,others), secondPicked, order, agrees⟩
  · have firstPerm := picks_perm firstPicked
    have secondPerm := picks_perm secondPicked
    have firstMem : first ∈ terms := firstPerm.mem_iff.mp List.mem_cons_self
    have secondMem : second ∈ terms :=
      firstPerm.mem_iff.mp (List.mem_cons_of_mem _ (secondPerm.mem_iff.mp List.mem_cons_self))
    obtain ⟨rest', firstPicked'⟩ := mem_picks secondMem
    have inRest : first ∈ rest' := by
      have member := (picks_perm firstPicked').mem_iff.mpr firstMem
      rcases List.mem_cons.mp member with same | tail
      · exact False.elim (order (by simp [same]))
      · exact tail
    obtain ⟨others', secondPicked'⟩ := mem_picks inRest
    refine ⟨(second,rest'), firstPicked', (first,others'), secondPicked', by dsimp only; omega, ?_⟩
    change shifts second.index = shifts first.index +
      ((lowest first.polynomial).getD 0-(lowest second.polynomial).getD 0) at agrees
    change shifts first.index = shifts second.index +
      ((lowest second.polynomial).getD 0-(lowest first.polynomial).getD 0)
    omega

private abbrev MergeChoice (ι : Type) := ShiftedSummand ι × ShiftedSummand ι × List (ShiftedSummand ι)

private def mergeChoices {ι : Type} (rank : ι → Nat) (terms : List (ShiftedSummand ι)) :
    List (MergeChoice ι) :=
  (picks terms).flatMap fun (first,rest) =>
    ((picks rest).filter fun (second,_) => decide (rank first.index ≤ rank second.index)).map
      fun (second,others) => (first,second,others)

private theorem mem_mergeChoices {ι : Type} {rank : ι → Nat} {terms : List (ShiftedSummand ι)}
    {first second : ShiftedSummand ι} {others : List (ShiftedSummand ι)} :
    (first,second,others) ∈ mergeChoices rank terms ↔
      ∃ rest, (first,rest) ∈ picks terms ∧ (second,others) ∈ picks rest ∧ rank first.index ≤ rank second.index := by
  simp only [mergeChoices, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,rest⟩, picked, ⟨⟨q,tail⟩, ⟨selected,order⟩, eq⟩⟩
    change (p,q,tail) = (first,second,others) at eq
    cases eq
    exact ⟨rest,picked,selected,order⟩
  · rintro ⟨rest,picked,selected,order⟩
    exact ⟨(first,rest),picked,(second,others),⟨selected,order⟩,rfl⟩

private def choiceEquation {ι : Type} (choice : MergeChoice ι) : ShiftEquation ι :=
  mergeEquation choice.1 choice.2.1

private def selectChoices {ι : Type} (implied : ShiftEquation ι → Bool) (choices : List (MergeChoice ι)) :
    List (MergeChoice ι) :=
  match choices.find? (fun choice => implied (choiceEquation choice)) with
  | none => choices
  | some choice => [choice]

private theorem selectChoices_subset {ι : Type} (implied : ShiftEquation ι → Bool)
    (choices : List (MergeChoice ι)) : selectChoices implied choices ⊆ choices := by
  intro choice member
  unfold selectChoices at member
  split at member
  · exact member
  · rename_i selected found
    have eq := List.mem_singleton.mp member
    rw [eq]
    exact List.mem_of_find?_eq_some found

private theorem selectChoices_has_holds {ι : Type} (implied : ShiftEquation ι → Bool)
    (choices : List (MergeChoice ι)) (shifts : ι → Int)
    (sound : ∀ eq, implied eq = true → eq.Holds shifts)
    (someChoice : ∃ choice ∈ choices, (choiceEquation choice).Holds shifts) :
    ∃ choice ∈ selectChoices implied choices, (choiceEquation choice).Holds shifts := by
  unfold selectChoices
  split
  · exact someChoice
  · rename_i selected found
    have tested := List.find?_some (p := fun choice => implied (choiceEquation choice)) found
    exact ⟨selected, List.mem_singleton_self _, sound _ tested⟩

/-- Enumerate systems of shift equations whose solutions make the Laurent
sum vanish. When a merge equation follows from the equations already
imposed, that branch suffices. A merge consumes one unit of fuel. -/
def zeroSystemsWith {ι : Type} (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool) :
    Nat → List (ShiftEquation ι) → List (ShiftedSummand ι) → List (List (ShiftEquation ι))
  | fuel, equations, terms =>
    let active := live terms
    if active.isEmpty then [equations]
    else match fuel with
    | 0 => []
    | fuel+1 =>
      (selectChoices (implied equations) (mergeChoices rank active)).flatMap fun (first,second,others) =>
        let next := mergeEquation first second :: equations
        if keep next then zeroSystemsWith rank keep implied fuel next (merged first second :: others) else []

theorem zeroSystemsWith_subset {ι : Type} (rank : ι → Nat)
    {keep keep' : List (ShiftEquation ι) → Bool}
    (weaker : ∀ eqs, keep eqs = true → keep' eqs = true)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (ShiftedSummand ι)) :
    zeroSystemsWith rank keep implied fuel equations terms ⊆
      zeroSystemsWith rank keep' implied fuel equations terms := by
  intro result included
  induction fuel generalizing equations terms with
  | zero =>
    simpa only [zeroSystemsWith] using included
  | succ fuel ih =>
    by_cases empty : (live terms).isEmpty = true
    · simpa only [zeroSystemsWith, ite_eq_left empty] using included
    · simp only [zeroSystemsWith, ite_eq_right empty, List.mem_flatMap] at included ⊢
      obtain ⟨⟨first,second,others⟩, member, included⟩ := included
      refine ⟨(first,second,others), member, ?_⟩
      split at included
      · rename_i retained
        rw [ite_eq_left (weaker _ retained)]
        exact ih _ _ included
      · simp at included

private theorem active_length {ι : Type} {terms : List (ShiftedSummand ι)}
    {first second : ShiftedSummand ι} {rest others : List (ShiftedSummand ι)}
    (p : (first,rest) ∈ picks (live terms)) (q : (second,others) ∈ picks rest) :
    others.length + 2 ≤ terms.length := by
  have a := (picks_perm p).length_eq
  have b := (picks_perm q).length_eq
  have c := List.length_filter_le (fun term => (lowest term.polynomial).isSome) terms
  simp only [List.length_cons] at a b
  unfold live at a
  omega

/-- A list of terms vanishes exactly on the union of the systems returned
by the merge search, as long as the pruning test keeps every satisfied
system and the fuel is at least the number of terms. -/
theorem zeroSystemsWith_iff {ι : Type} (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (implied : List (ShiftEquation ι) → ShiftEquation ι → Bool)
    (shifts : ι → Int) (keep_sound : ∀ eqs, (∀ eq ∈ eqs, eq.Holds shifts) → keep eqs = true)
    (implied_sound : ∀ eqs, (∀ eq ∈ eqs, eq.Holds shifts) →
      ∀ eq, implied eqs eq = true → eq.Holds shifts)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (ShiftedSummand ι))
    (enough : terms.length ≤ fuel) :
    (∃ eqs ∈ zeroSystemsWith rank keep implied fuel equations terms, ∀ eq ∈ eqs, eq.Holds shifts) ↔
      (∀ eq ∈ equations, eq.Holds shifts) ∧ ∀ degree, summandCoefficient terms shifts degree = 0 := by
  induction fuel generalizing equations terms with
  | zero =>
    have empty : terms = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty, zeroSystemsWith, live, summandCoefficient]
  | succ fuel ih =>
    by_cases empty : (live terms).isEmpty = true
    · have nil : live terms = [] := List.isEmpty_iff.mp empty
      have zero (degree : Int) := (live_coefficient terms shifts degree).symm
      simp only [nil, summandCoefficient, List.map_nil, List.sum_nil] at zero
      simp [zeroSystemsWith, empty, summandCoefficient, zero]
    · have nonempty : live terms ≠ [] := fun h => empty (by simp [h])
      have leading (term : ShiftedSummand ι) (member : term ∈ live terms) :
          (lowest term.polynomial).isSome = true := (List.mem_filter.mp member).2
      simp only [zeroSystemsWith, ite_eq_right empty, List.mem_flatMap]
      constructor
      · rintro ⟨eqs, ⟨⟨first,second,others⟩, member, included⟩, holds⟩
        obtain ⟨rest, firstPicked, secondPicked, _⟩ := mem_mergeChoices.mp
          (selectChoices_subset _ _ member)
        split at included
        · have enough' : (merged first second :: others).length ≤ fuel := by
            have size := active_length firstPicked secondPicked
            simp only [List.length_cons]
            omega
          obtain ⟨constraintsHold, vanish⟩ := (ih _ _ enough').mp ⟨eqs,included,holds⟩
          refine ⟨fun eq mem => constraintsHold eq (List.mem_cons_of_mem _ mem), ?_⟩
          intro degree
          have mergedEq := constraintsHold _ List.mem_cons_self
          have reorder := ((picks_perm secondPicked).cons first).trans (picks_perm firstPicked)
          rw [← live_coefficient terms shifts degree, ← coefficient_perm reorder shifts degree,
            ← merged_coefficient first second others shifts degree mergedEq]
          exact vanish degree
        · simp at included
      · rintro ⟨holds, vanish⟩
        have someChoice : ∃ choice ∈ mergeChoices rank (live terms), (choiceEquation choice).Holds shifts := by
          obtain ⟨⟨first,rest⟩, firstPicked, ⟨second,others⟩, secondPicked, order, agrees⟩ :=
            ordered_matching_leads rank (live terms) shifts nonempty leading
              (fun degree => (live_coefficient terms shifts degree).trans (vanish degree))
          exact ⟨(first,second,others), mem_mergeChoices.mpr ⟨rest,firstPicked,secondPicked,order⟩, agrees⟩
        obtain ⟨⟨first,second,others⟩, member, agree⟩ :=
          selectChoices_has_holds (implied equations) _ shifts (implied_sound equations holds) someChoice
        obtain ⟨rest, firstPicked, secondPicked, _⟩ := mem_mergeChoices.mp
          (selectChoices_subset _ _ member)
        have enough' : (merged first second :: others).length ≤ fuel := by
          have size := active_length firstPicked secondPicked
          simp only [List.length_cons]
          omega
        have nextHolds : ∀ eq ∈ mergeEquation first second :: equations, eq.Holds shifts := by
          intro eq mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact agree
          · exact holds eq mem
        have nextVanish (degree : Int) :
            summandCoefficient (merged first second :: others) shifts degree = 0 := by
          have reorder := ((picks_perm secondPicked).cons first).trans (picks_perm firstPicked)
          rw [merged_coefficient first second others shifts degree agree,
            coefficient_perm reorder shifts degree, live_coefficient terms]
          exact vanish degree
        obtain ⟨eqs, included, allHold⟩ := (ih _ _ enough').mpr ⟨nextHolds,nextVanish⟩
        refine ⟨eqs, ⟨(first,second,others), member, ?_⟩, allHold⟩
        simpa only [ite_eq_left (keep_sound _ nextHolds)] using included

/-- Enumerate all permitted merges without testing for implied shift equations. -/
def zeroSystems {ι : Type} (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool) :
    Nat → List (ShiftEquation ι) → List (ShiftedSummand ι) → List (List (ShiftEquation ι)) :=
  zeroSystemsWith rank keep (fun _ _ => false)

theorem zeroSystems_subset {ι : Type} (rank : ι → Nat)
    {keep keep' : List (ShiftEquation ι) → Bool}
    (weaker : ∀ eqs, keep eqs = true → keep' eqs = true)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (ShiftedSummand ι)) :
    zeroSystems rank keep fuel equations terms ⊆ zeroSystems rank keep' fuel equations terms :=
  zeroSystemsWith_subset rank weaker _ fuel equations terms

theorem zeroSystems_iff {ι : Type} (rank : ι → Nat) (keep : List (ShiftEquation ι) → Bool)
    (shifts : ι → Int) (keep_sound : ∀ eqs, (∀ eq ∈ eqs, eq.Holds shifts) → keep eqs = true)
    (fuel : Nat) (equations : List (ShiftEquation ι)) (terms : List (ShiftedSummand ι))
    (enough : terms.length ≤ fuel) :
    (∃ eqs ∈ zeroSystems rank keep fuel equations terms, ∀ eq ∈ eqs, eq.Holds shifts) ↔
      (∀ eq ∈ equations, eq.Holds shifts) ∧ ∀ degree, summandCoefficient terms shifts degree = 0 :=
  zeroSystemsWith_iff rank keep _ shifts keep_sound (by simp) fuel equations terms enough

end Jones.SparseLaurent
