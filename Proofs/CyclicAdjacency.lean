import Init.Data.List.Lemmas

/-! Consecutive entries of a cyclic list made by concatenating nonempty
blocks. Two adjacent entries either lie in one block or straddle the join
between consecutive blocks. -/

namespace Jones.CyclicAdjacency

def linearPairs (xs : List α) : List (α × α) := xs.zip (xs.drop 1)

def cyclicPairs (xs : List α) : List (α × α) := xs.zip (xs.drop 1 ++ xs.take 1)

private def joiningPair (xs ys : List α) : List (α × α) :=
  (xs.getLast?.bind fun x => ys.head?.map fun y => (x,y)).toList

private theorem mem_joiningPair {xs ys : List α} {x y : α} :
    (x,y) ∈ joiningPair xs ys ↔ xs.getLast? = some x ∧ ys.head? = some y := by
  cases h : xs.getLast? <;> cases k : ys.head? <;> simp [joiningPair,h,k,eq_comm]

theorem linearPairs_cons (x : α) (xs : List α) :
    linearPairs (x::xs) = (xs.head?.map fun y => (x,y)).toList ++ linearPairs xs := by
  cases xs <;> rfl

private theorem linearPairs_append (xs ys : List α) :
    linearPairs (xs ++ ys) = linearPairs xs ++ joiningPair xs ys ++ linearPairs ys := by
  induction xs with
  | nil => simp [linearPairs,joiningPair]
  | cons x tail ih =>
    cases tail with
    | nil =>
      rw [show [x] ++ ys = x::ys from rfl,linearPairs_cons]
      simp [joiningPair,linearPairs]
    | cons y tail =>
      change (x,y) :: linearPairs ((y::tail) ++ ys) =
        (x,y) :: (linearPairs (y::tail) ++ joiningPair (y::tail) ys ++ linearPairs ys)
      rw [ih]

private theorem zip_tail_append (xs : List α) (head : α) :
    xs.zip (xs.drop 1 ++ [head]) = linearPairs xs ++ (xs.getLast?.map fun x => (x,head)).toList := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      change (a,b) :: (b::tail).zip (tail ++ [head]) = _
      rw [show (b::tail).zip (tail ++ [head]) = _ from ih]
      simp [linearPairs_cons]

private theorem cyclicPairs_eq (xs : List α) : cyclicPairs xs = linearPairs xs ++ joiningPair xs xs := by
  cases xs with
  | nil => rfl
  | cons a tail =>
    change (a::tail).zip ((a::tail).drop 1 ++ [a]) = _
    rw [zip_tail_append]
    cases h : (a::tail).getLast? <;> simp [joiningPair,h]

theorem linearPairs_mem {xs : List α} {x y : α} (member : (x,y) ∈ linearPairs xs) : x ∈ xs ∧ y ∈ xs := by
  have pair := List.of_mem_zip member
  exact ⟨pair.1,List.mem_of_mem_drop pair.2⟩

private theorem linearPairs_index {xs : List α} {x y : α} (member : (x,y) ∈ linearPairs xs) :
    ∃ (i : Nat) (hi : i < xs.length) (hj : i+1 < xs.length), xs[i] = x ∧ xs[i+1] = y := by
  unfold linearPairs at member
  obtain ⟨i,hi,atPair⟩ := List.mem_iff_getElem.mp member
  have fit : i < xs.length ∧ i+1 < xs.length := by
    simp only [List.length_zip,List.length_drop] at hi
    omega
  simp only [List.getElem_zip,List.getElem_drop,Nat.add_comm 1 i] at atPair
  exact ⟨i,fit.1,fit.2,Prod.mk.inj atPair⟩

private theorem index_of_marked {xs : List α} {key : α → β} (unique : (xs.map key).Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) {a : α}
    (first : xs[i] = a) (second : xs[j] = a) : i = j := by
  apply (unique.getElem_inj (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp
  simp only [List.getElem_map,first,second]

private theorem marked_at (pre post : List α) (a : α) : (pre ++ a::post)[pre.length] = a := by
  rw [List.getElem_append_right (as := pre) (Nat.le_refl _)]
  simp

private theorem marked_two_at (pre mid post : List α) (a b : α) :
    (pre ++ (a :: (mid ++ b :: post)))[pre.length+1+mid.length] = b := by
  rw [List.getElem_append_right (as := pre) (by omega)]
  have offset : pre.length+1+mid.length-pre.length = mid.length+1 := by omega
  simp only [offset,List.getElem_cons_succ]
  exact marked_at mid post b

/-- With distinct keys, linearly consecutive entries have no intervening entries. -/
theorem linearPairs_marked {pre mid post : List α} {a b : α} {key : α → β}
    (unique : ((pre ++ (a :: (mid ++ b :: post))).map key).Nodup)
    (pair : (a,b) ∈ linearPairs (pre ++ (a :: (mid ++ b :: post)))) : mid = [] := by
  obtain ⟨i,hi,hj,left,right⟩ := linearPairs_index pair
  have first := index_of_marked unique hi _ left (marked_at pre (mid ++ b::post) a)
  have second := index_of_marked unique hj _ right (marked_two_at pre mid post a b)
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Two marked entries cannot appear consecutively in reverse order when keys are distinct. -/
theorem linearPairs_marked_reverse {pre mid post : List α} {a b : α} {key : α → β}
    (unique : ((pre ++ (a :: (mid ++ b :: post))).map key).Nodup)
    (pair : (b,a) ∈ linearPairs (pre ++ (a :: (mid ++ b :: post)))) : False := by
  obtain ⟨i,hi,hj,right,left⟩ := linearPairs_index pair
  have first := index_of_marked unique hi _ right (marked_two_at pre mid post a b)
  have second := index_of_marked unique hj _ left (marked_at pre (mid ++ b::post) a)
  omega

theorem different_keys_of_linearPairs {xs : List α} {x y : α} {key : α → β}
    (unique : (xs.map key).Nodup) (member : (x,y) ∈ linearPairs xs) : key x ≠ key y := by
  induction xs with
  | nil => simp [linearPairs] at member
  | cons a tail ih =>
    have ⟨outside,rest⟩ := List.nodup_cons.mp unique
    rw [linearPairs_cons] at member
    rcases List.mem_append.mp member with first | later
    · cases h : tail.head? with
      | none => simp [h] at first
      | some b =>
        have same : (x,y) = (a,b) := by simpa [h] using first
        obtain ⟨first,second⟩ := Prod.mk.inj same
        intro sameKey
        exact outside (List.mem_map.mpr ⟨b,List.mem_of_head? h,
          (congrArg key second).symm.trans (sameKey.symm.trans (congrArg key first))⟩)
    · exact ih rest later

private theorem head_flatMap {xs : List α} {block : α → List β} (nonempty : ∀ x ∈ xs, block x ≠ []) :
    (xs.flatMap block).head? = xs.head?.bind (fun x => (block x).head?) := by
  cases xs with
  | nil => rfl
  | cons first rest =>
    have h := nonempty first List.mem_cons_self
    cases eq : block first with
    | nil => contradiction
    | cons a tail => simp [eq]

private theorem last_flatMap {xs : List α} {block : α → List β} (nonempty : ∀ x ∈ xs, block x ≠ []) :
    (xs.flatMap block).getLast? = xs.getLast?.bind (fun x => (block x).getLast?) := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons second tail =>
      have tailNonempty (x : α) (member : x ∈ second::tail) := nonempty x (List.mem_cons_of_mem _ member)
      rw [List.flatMap_cons,List.getLast?_append,ih tailNonempty,List.getLast?_cons_cons]
      cases eq : (second::tail).getLast? with
      | none => simp at eq
      | some endPoint =>
        have has := tailNonempty endPoint (List.mem_of_getLast? eq)
        cases lastCode : block endPoint with
        | nil => contradiction
        | cons a tail => simp [lastCode,List.getLast?_eq_some_getLast (by simp : a::tail ≠ [])]

private theorem linearPairs_flatMap {xs : List α} {block : α → List β} {a b : β}
    (nonempty : ∀ x ∈ xs, block x ≠ []) (member : (a,b) ∈ linearPairs (xs.flatMap block)) :
    (∃ x ∈ xs, (a,b) ∈ linearPairs (block x)) ∨
    ∃ x y, (x,y) ∈ linearPairs xs ∧ (block x).getLast? = some a ∧ (block y).head? = some b := by
  induction xs with
  | nil => simp [linearPairs] at member
  | cons first rest ih =>
    simp only [List.flatMap_cons,linearPairs_append,List.mem_append] at member
    have tailNonempty (x : α) (included : x ∈ rest) := nonempty x (List.mem_cons_of_mem _ included)
    rcases member with (same | joined) | later
    · exact Or.inl ⟨first,List.mem_cons_self,same⟩
    · obtain ⟨endFirst,startRest⟩ := mem_joiningPair.mp joined
      rw [head_flatMap tailNonempty] at startRest
      cases h : rest.head? with
      | none => simp [h] at startRest
      | some second =>
        have firstPair : (first,second) ∈ linearPairs (first::rest) := by simp [linearPairs_cons,h]
        exact Or.inr ⟨first,second,firstPair,endFirst,by simpa [h] using startRest⟩
    · rcases ih tailNonempty later with ⟨x,inTail,same⟩ | ⟨x,y,inTail,last,head⟩
      · exact Or.inl ⟨x,List.mem_cons_of_mem _ inTail,same⟩
      · exact Or.inr ⟨x,y,by simp [linearPairs_cons,List.mem_append,inTail],last,head⟩

theorem cyclicPairs_cases {xs : List α} {x y : α} (member : (x,y) ∈ cyclicPairs xs) :
    (x,y) ∈ linearPairs xs ∨ xs.getLast? = some x ∧ xs.head? = some y := by
  rw [cyclicPairs_eq,List.mem_append,mem_joiningPair] at member
  exact member

/-- A cyclic adjacent pair lies in a single block or crosses a cyclic block join. -/
theorem cyclicPairs_flatMap {xs : List α} {block : α → List β} {a b : β}
    (nonempty : ∀ x ∈ xs, block x ≠ []) (member : (a,b) ∈ cyclicPairs (xs.flatMap block)) :
    (∃ x ∈ xs, (a,b) ∈ linearPairs (block x)) ∨
    ∃ x y, (x,y) ∈ cyclicPairs xs ∧ (block x).getLast? = some a ∧ (block y).head? = some b := by
  rw [cyclicPairs_eq,List.mem_append] at member
  rcases member with linear | wrap
  · rcases linearPairs_flatMap nonempty linear with inside | ⟨x,y,pair,last,head⟩
    · exact Or.inl inside
    · exact Or.inr ⟨x,y,by rw [cyclicPairs_eq]; exact List.mem_append_left _ pair,last,head⟩
  · obtain ⟨endVisits,startVisits⟩ := mem_joiningPair.mp wrap
    rw [last_flatMap nonempty] at endVisits
    rw [head_flatMap nonempty] at startVisits
    cases last : xs.getLast? with
    | none => simp [last] at endVisits
    | some x =>
      cases head : xs.head? with
      | none => simp [head] at startVisits
      | some y =>
        refine Or.inr ⟨x,y,?_,by simpa [last] using endVisits,by simpa [head] using startVisits⟩
        rw [cyclicPairs_eq]
        exact List.mem_append_right _ (mem_joiningPair.mpr ⟨last,head⟩)

end Jones.CyclicAdjacency
