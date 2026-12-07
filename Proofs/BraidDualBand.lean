import Proofs.SignedBraidStairs

/-! Artin presentations of the signed band connecting two strand positions. -/

namespace Jones.BraidDualBand

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent

private def letter (k : Nat) (bound : k < n) (s : Sign) : Crossing n := ⟨⟨k,bound⟩,s⟩

/-- The band from strand `low` to strand `low+length+1`, written as a
conjugate of the crossing at its upper endpoint. -/
def band (low length : Nat) (fits : low+length < n) (s : Sign) : BraidWord n :=
  let base := stair low length (by omega) .positive
  inverse base ++ [letter (low+length) fits s] ++ base

private theorem inverse_in_bounds (w : BraidWord n) (k l : Nat)
    (bounds : ∀ c ∈ w, k ≤ c.index.val ∧ c.index.val < l) :
    ∀ c ∈ inverse w, k ≤ c.index.val ∧ c.index.val < l := by
  induction w with
  | nil => simp [inverse]
  | cons c tail ih =>
    intro d hd
    change d ∈ inverse tail ++ [_] at hd
    rcases List.mem_append.mp hd with inner | last
    · exact ih (fun a ha => bounds a (List.mem_cons_of_mem _ ha)) d inner
    · cases List.mem_singleton.mp last
      exact bounds c List.mem_cons_self

/-- The same band is a conjugate of the crossing at its lower endpoint. -/
theorem band_from_lower (low length : Nat) (fits : low+length < n) (s : Sign) :
    stair (low+1) length (by omega) .positive ++ [letter low (by omega) s] ++
      inverse (stair (low+1) length (by omega) .positive) ≈ₐ band low length fits s := by
  induction length with
  | zero => exact .refl _
  | succ k ih =>
    let i : Fin n := ⟨low+k,by omega⟩
    let j : Fin n := ⟨low+k+1,by omega⟩
    let x : Crossing n := ⟨i,.positive⟩
    let x' : Crossing n := ⟨i,.negative⟩
    let y : Crossing n := ⟨j,.positive⟩
    let y' : Crossing n := ⟨j,.negative⟩
    let mid : Crossing n := ⟨i,s⟩
    let dst : Crossing n := ⟨j,s⟩
    let u : BraidWord n := stair low k (by omega) .positive
    let v : BraidWord n := stair (low+1) k (by omega) .positive
    let first : Crossing n := letter low (by omega) s
    have vSplit : stair (low+1) (k+1) (by omega) .positive = y :: v := by
      simp only [stair, y, j]
      congr 2
      apply Fin.ext
      change low+1+k = low+k+1
      omega
    have hi (c : Crossing n) (hc : c ∈ u) : low ≤ c.index.val ∧ c.index.val < low+k :=
      mem_bounds hc
    have left := commute_words [y] (inverse u) (by
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp ha
      have h := (inverse_in_bounds u low (low+k) hi b hb).2
      exact .inr (by change b.index.val+1 < low+k+1; omega))
    have right := commute_words u [y'] (by
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      have h := (hi a ha).2
      exact .inl (by change a.index.val+1 < low+k+1; omega))
    have swap := conjugate_adjacent i j s rfl
    rw [vSplit]
    have step : v ++ [first] ++ inverse v ≈ₐ inverse u ++ [mid] ++ u := ih (by omega)
    change (y :: v) ++ [first] ++ (inverse v ++ [y']) ≈ₐ
      (inverse u ++ [x']) ++ [dst] ++ (x :: u)
    calc
      _ ≈ₐ [y] ++ (inverse u ++ [mid] ++ u) ++ [y'] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using step.context [y] [y']
      _ ≈ₐ inverse u ++ [y,mid] ++ (u ++ [y']) := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using left.context [] ([mid] ++ u ++ [y'])
      _ ≈ₐ inverse u ++ [y,mid,y'] ++ u := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
          right.context (inverse u ++ [y,mid]) []
      _ ≈ₐ _ := by
        simpa only [x,x',y,y',mid,dst,List.append_assoc,List.cons_append,List.nil_append] using swap.context (inverse u) u

theorem inverse_append (u v : BraidWord n) : inverse (u ++ v) = inverse v ++ inverse u := by
  induction u with
  | nil => simp [inverse]
  | cons c u ih => simp only [List.cons_append,inverse,ih,List.append_assoc]

/-- Slide the positive band on the upper interval across the positive band
on the lower interval sharing its first endpoint. -/
theorem slide_upper (low l r : Nat) (fits : low+l+1+r < n) :
    band (low+l+1) r fits .positive ++ band low l (by omega) .positive ≈ₐ
      band low l (by omega) .positive ++ band low (l+1+r) (by omega) .positive := by
  let u : BraidWord n := stair low l (by omega) .positive
  let v : BraidWord n := stair (low+l+1) r (by omega) .positive
  let x : Crossing n := letter (low+l) (by omega) .positive
  let x' : Crossing n := letter (low+l) (by omega) .negative
  let y : Crossing n := letter (low+l+1+r) fits .positive
  let upper := band (low+l+1) r fits .positive
  let lower := band low l (by omega : low+l < n) .positive
  let across := band low (l+1+r) (by omega : low+(l+1+r) < n) .positive
  have split : stair low (l+1+r) (by omega) .positive = v ++ x :: u := by
    rw [stair_split low (l+1) r]
    rfl
  have acrossForm : across = inverse u ++ [x'] ++ upper ++ [x] ++ u := by
    unfold across band upper
    rw [split]
    have last : letter (low+(l+1+r)) (by omega) .positive = y := by
      unfold letter y
      congr 1
      apply Fin.ext
      change low+(l+1+r) = low+l+1+r
      omega
    change inverse (v ++ ([x] ++ u)) ++ [letter (low+(l+1+r)) (by omega) .positive] ++
      (v ++ ([x] ++ u)) = _
    rw [inverse_append,last]
    simp only [inverse,x,x',v,letter,List.append_assoc,List.cons_append,List.nil_append]
    simp only [band,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have below (c : Crossing n) (hc : c ∈ inverse u) : c.index.val < low+l :=
    (inverse_in_bounds u low (low+l) (fun d hd => mem_bounds hd) c hc).2
  have above (c : Crossing n) (hc : c ∈ upper) : low+l+1 ≤ c.index.val := by
    change c ∈ inverse v ++ [y] ++ v at hc
    rcases List.mem_append.mp hc with left | right
    · rcases List.mem_append.mp left with h | h
      · exact (inverse_in_bounds v (low+l+1) (low+l+1+r) (fun d hd => mem_bounds hd) c h).1
      · obtain rfl := List.mem_singleton.mp h
        change low+l+1 ≤ low+l+1+r
        omega
    · exact (mem_bounds right).1
  have commute := commute_words upper (inverse u) (fun a ha b hb => .inr (by
    have aBound := above a ha
    have bBound := below b hb
    omega))
  change upper ++ lower ≈ₐ lower ++ across
  change upper ++ (inverse u ++ [x] ++ u) ≈ₐ (inverse u ++ [x] ++ u) ++ across
  rw [acrossForm]
  calc
    _ ≈ₐ (inverse u ++ upper) ++ [x] ++ u := by
      simpa only [List.append_assoc,List.nil_append] using commute.context [] ([x] ++ u)
    _ ≈ₐ inverse u ++ [x,x'] ++ upper ++ [x] ++ u := by
      have insert := Equivalent.step (.context (inverse u) (upper ++ [x] ++ u) (.cancel x.index .positive))
      simpa only [x,x',letter,Sign.flip,List.append_assoc,List.nil_append] using insert.symm
    _ ≈ₐ _ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (append_inverse_cancel u).symm.context (inverse u ++ [x]) ([x'] ++ upper ++ [x] ++ u)

private theorem frame_mul (p q a b : BraidWord n) (inside : q ++ p ≈ₐ []) :
    (p ++ a ++ q) ++ (p ++ b ++ q) ≈ₐ p ++ (a ++ b) ++ q := by
  simpa only [List.append_assoc,List.nil_append] using inside.context (p ++ a) (b ++ q)

private theorem framed_braid (p q : BraidWord n) (x y : Crossing n)
    (inside : q ++ p ≈ₐ []) (relation : [y,x,y] ≈ₐ [x,y,x]) :
    (p ++ [y] ++ q) ++ (p ++ [x] ++ q) ++ (p ++ [y] ++ q) ≈ₐ
      (p ++ [x] ++ q) ++ (p ++ [y] ++ q) ++ (p ++ [x] ++ q) := by
  calc
    _ ≈ₐ (p ++ ([y] ++ [x]) ++ q) ++ (p ++ [y] ++ q) :=
      by simpa only [List.nil_append] using (frame_mul p q [y] [x] inside).context [] _
    _ ≈ₐ p ++ [y,x,y] ++ q := frame_mul p q [y,x] [y] inside
    _ ≈ₐ p ++ [x,y,x] ++ q := relation.context p q
    _ ≈ₐ (p ++ [x,y] ++ q) ++ (p ++ [x] ++ q) := (frame_mul p q [x,y] [x] inside).symm
    _ ≈ₐ _ := by simpa only [List.nil_append,List.cons_append] using (frame_mul p q [x] [y] inside).symm.context [] _

private theorem cancel_left (p u v : BraidWord n) (move : p ++ u ≈ₐ p ++ v) : u ≈ₐ v := by
  calc
    u ≈ₐ inverse p ++ (p ++ u) := by
      simpa only [List.append_assoc,List.nil_append] using (inverse_append_cancel p).symm.context [] u
    _ ≈ₐ inverse p ++ (p ++ v) := by simpa only [List.append_nil] using move.context (inverse p) []
    _ ≈ₐ v := by simpa only [List.append_assoc,List.nil_append] using (inverse_append_cancel p).context [] v

/-- Slide the positive band on the lower interval across the positive band
on the upper interval. Together with `slide_upper` this gives the three
positive factorizations for the same three endpoints. -/
theorem slide_lower (low l r : Nat) (fits : low+l+1+r < n) :
    band (low+l+1) r fits .positive ++ band low l (by omega) .positive ≈ₐ
      band low (l+1+r) (by omega) .positive ++ band (low+l+1) r fits .positive := by
  let u : BraidWord n := stair low l (by omega) .positive
  let v : BraidWord n := stair (low+l+2) r (by omega) .positive
  let x : Crossing n := letter (low+l) (by omega) .positive
  let y : Crossing n := letter (low+l+1) (by omega) .positive
  let p := v ++ inverse u
  let q := inverse v ++ u
  let a := band low l (by omega : low+l < n) .positive
  let b := band (low+l+1) r fits .positive
  let c := band low (l+1+r) (by omega : low+(l+1+r) < n) .positive
  have lowBounds (d : Crossing n) (h : d ∈ u) : low ≤ d.index.val ∧ d.index.val < low+l := mem_bounds h
  have highBounds (d : Crossing n) (h : d ∈ v) : low+l+2 ≤ d.index.val ∧ d.index.val < low+l+2+r :=
    mem_bounds h
  have lowerBound (d : Crossing n) (h : d ∈ inverse u) : d.index.val < low+l :=
    (inverse_in_bounds u low (low+l) lowBounds d h).2
  have higherBound (d : Crossing n) (h : d ∈ inverse v) : low+l+2 ≤ d.index.val :=
    (inverse_in_bounds v (low+l+2) (low+l+2+r) highBounds d h).1
  have invCommute := commute_words (inverse v) (inverse u) (by
    intro d hd e he
    have h := higherBound d hd
    have k := lowerBound e he
    exact .inr (by omega))
  have xCommute := commute_words (inverse v) [x] (by
    intro d hd e he
    obtain rfl := List.mem_singleton.mp he
    have h := higherBound d hd
    exact .inr (by change low+l+1 < d.index.val; omega))
  have yCommute := commute_words u [y] (by
    intro d hd e he
    obtain rfl := List.mem_singleton.mp he
    have h := (lowBounds d hd).2
    exact .inl (by change d.index.val+1 < low+l+1; omega))
  have cross := commute_words u (inverse v) (by
    intro d hd e he
    have h := (lowBounds d hd).2
    have k := higherBound e he
    exact .inl (by omega))
  have aFrame : a ≈ₐ p ++ [x] ++ q := by
    change inverse u ++ [x] ++ u ≈ₐ _
    calc
      _ ≈ₐ v ++ inverse v ++ inverse u ++ [x] ++ u := by
        simpa only [List.append_assoc,List.nil_append] using
          (append_inverse_cancel v).symm.context [] (inverse u ++ [x] ++ u)
      _ ≈ₐ v ++ inverse u ++ inverse v ++ [x] ++ u := by
        simpa only [List.append_assoc] using invCommute.context v ([x] ++ u)
      _ ≈ₐ _ := by
        simpa only [p,q,List.append_assoc] using xCommute.context (v ++ inverse u) u
  have bFrame : b ≈ₐ p ++ [y] ++ q := by
    calc
      _ ≈ₐ v ++ [y] ++ inverse v := (band_from_lower _ _ fits .positive).symm
      _ ≈ₐ v ++ inverse u ++ u ++ [y] ++ inverse v := by
        simpa only [List.append_assoc,List.nil_append] using
          (inverse_append_cancel u).symm.context v ([y] ++ inverse v)
      _ ≈ₐ v ++ inverse u ++ [y] ++ u ++ inverse v := by
        simpa only [List.append_assoc] using yCommute.context (v ++ inverse u) (inverse v)
      _ ≈ₐ _ := by
        simpa only [p,q,List.append_assoc,List.append_nil] using cross.context (v ++ inverse u ++ [y]) []
  have inner : q ++ p ≈ₐ [] := by
    calc
      _ ≈ₐ inverse v ++ v ++ u ++ inverse u := by
        simpa only [p,q,List.append_assoc] using
          (commute_words u v (by
            intro d hd e he
            have h := (lowBounds d hd).2
            have k := (highBounds e he).1
            exact .inl (by omega))).context (inverse v) (inverse u)
      _ ≈ₐ u ++ inverse u := by
        simpa only [List.append_assoc,List.nil_append] using
          (inverse_append_cancel v).context [] (u ++ inverse u)
      _ ≈ₐ [] := append_inverse_cancel u
  have rel : [y,x,y] ≈ₐ [x,y,x] :=
    (braid_signed_right y.index x.index .positive .positive (.inr rfl)).trans (.refl _)
  have mul {x y x' y' : BraidWord n} (e : x ≈ₐ x') (f : y ≈ₐ y') :
      x ++ y ≈ₐ x' ++ y' := by
    exact (by simpa only [List.nil_append] using e.context [] y : x ++ y ≈ₐ x' ++ y).trans
      (by simpa only [List.append_nil] using f.context x' [])
  have braid : b ++ a ++ b ≈ₐ a ++ b ++ a :=
    (mul (mul bFrame aFrame) bFrame).trans ((framed_braid p q x y inner rel).trans (mul (mul aFrame bFrame) aFrame).symm)
  have slide : b ++ a ≈ₐ a ++ c := slide_upper low l r fits
  change b ++ a ≈ₐ c ++ b
  apply cancel_left a
  have step : b ++ a ++ b ≈ₐ a ++ c ++ b := by
    simpa only [List.nil_append,List.append_assoc] using slide.context [] b
  simpa only [List.append_assoc] using braid.symm.trans step

private theorem inverse_involution (w : BraidWord n) : inverse (inverse w) = w := by
  induction w with
  | nil => rfl
  | cons c tail ih =>
    have flip : inverse (inverse [c]) = [c] := by
      obtain ⟨i,s⟩ := c
      cases s <;> rfl
    have raw : inverse (inverse (c :: tail)) = inverse (inverse [c]) ++ inverse (inverse tail) :=
      inverse_append _ _
    rw [raw,flip,ih,List.singleton_append]

theorem inverse_band (low length : Nat) (fits : low+length < n) (s : Sign) :
    inverse (band low length fits s) = band low length fits s.flip := by
  simp only [band,inverse_append,inverse_involution]
  rw [List.append_assoc]
  rfl

theorem band_bounds (low length : Nat) (fits : low+length < n) (s : Sign)
    {c : Crossing n} (hc : c ∈ band low length fits s) :
    low ≤ c.index.val ∧ c.index.val ≤ low+length := by
  let base : BraidWord n := stair low length (by omega) .positive
  have bounds (d : Crossing n) (hd : d ∈ base) : low ≤ d.index.val ∧ d.index.val < low+length := mem_bounds hd
  change c ∈ inverse base ++ [letter (low+length) fits s] ++ base at hc
  rcases List.mem_append.mp hc with left | right
  · rcases List.mem_append.mp left with h | h
    · obtain ⟨above,below⟩ := inverse_in_bounds base low (low+length) bounds c h
      exact ⟨above,Nat.le_of_lt below⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Nat.le_add_right ..,Nat.le_refl _⟩
  · exact ⟨(bounds c right).1,Nat.le_of_lt (bounds c right).2⟩

theorem commute_separated (lo a hi b : Nat) (alo : lo+a < n) (bhi : hi+b < n)
    (s t : Sign) (apart : lo+a+1 < hi) :
    band lo a alo s ++ band hi b bhi t ≈ₐ band hi b bhi t ++ band lo a alo s := by
  apply commute_words
  intro c hc d hd
  have l := (band_bounds lo a alo s hc).2
  have r := (band_bounds hi b bhi t hd).1
  exact .inl (by omega)

/-- A signed band commutes with every word whose crossings lie strictly
between its two endpoints. -/
theorem commute_enclosed (lo length : Nat) (fits : lo+length < n) (s : Sign) (w : BraidWord n)
    (inside : ∀ c ∈ w, lo < c.index.val ∧ c.index.val < lo+length) :
    band lo length fits s ++ w ≈ₐ w ++ band lo length fits s := by
  let u : BraidWord n := stair lo length (by omega) .positive
  let v : BraidWord n := w.map lowerGap
  let x := letter (lo+length) fits s
  have slide : u ++ w ≈ₐ v ++ u := shift_supported_word lo length _ .positive w inside
  have back : inverse u ++ v ≈ₐ w ++ inverse u := by
    calc
      _ ≈ₐ inverse u ++ v ++ u ++ inverse u := by
        simpa only [List.append_assoc,List.append_nil] using
          (append_inverse_cancel u).symm.context (inverse u ++ v) []
      _ ≈ₐ inverse u ++ u ++ w ++ inverse u := by
        simpa only [List.append_assoc] using slide.symm.context (inverse u) (inverse u)
      _ ≈ₐ _ := by
        simpa only [List.append_assoc,List.nil_append] using (inverse_append_cancel u).context [] (w ++ inverse u)
  have middle := commute_words [x] v (by
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    have h := inside d hd
    exact .inr (by change d.index.val-1+1 < lo+length; omega))
  change (inverse u ++ [x] ++ u) ++ w ≈ₐ w ++ (inverse u ++ [x] ++ u)
  calc
    _ ≈ₐ inverse u ++ [x] ++ v ++ u := by
      simpa only [List.append_assoc,List.append_nil] using slide.context (inverse u ++ [x]) []
    _ ≈ₐ inverse u ++ v ++ [x] ++ u := by
      simpa only [List.append_assoc] using middle.context (inverse u) u
    _ ≈ₐ _ := by simpa only [List.append_assoc,List.nil_append] using back.context [] ([x] ++ u)

private theorem lower_inverse (w : BraidWord n) :
    (inverse w).map lowerGap = inverse (w.map lowerGap) := by
  induction w with
  | nil => rfl
  | cons c tail ih =>
    simp only [inverse,List.map_append,List.map_cons,List.map_nil,ih]
    rfl

private theorem lower_stair (low count : Nat) (fits : low+count ≤ n) (pos : 0 < low) (s : Sign) :
    (stair low count fits s).map lowerGap = stair (low-1) count (by omega) s := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [stair,List.map_cons,ih (by omega),lowerGap]
    congr 2
    apply Fin.ext
    change low+k-1 = low-1+k
    omega

/-- Slide a band past the Coxeter word, moving each of its nonzero endpoints
down one position. -/
theorem rotate_band (low length : Nat) (fits : low+length < n) (pos : 0 < low) (s : Sign) :
    stair (n := n) 0 n (by omega) .positive ++ band low length fits s ≈ₐ
      band (low-1) length (by omega) s ++ stair (n := n) 0 n (by omega) .positive := by
  have move := shift_supported_word 0 n (by omega) .positive (band low length fits s) (by
    intro c hc
    have bounds := band_bounds low length fits s hc
    omega)
  have lowered : (band low length fits s).map lowerGap = band (low-1) length (by omega) s := by
    simp only [band,List.map_append,lower_inverse,lower_stair low length _ pos,List.map_cons,List.map_nil]
    have core : lowerGap (letter (low+length) fits s) = letter (low-1+length) (by omega) s := by
      unfold lowerGap letter
      congr 1
      apply Fin.ext
      change low+length-1 = low-1+length
      omega
    rw [core]
  rwa [lowered] at move

/-- Slide the base crossing past the Coxeter word. Its lower endpoint moves
around the boundary of the strand positions to become the upper endpoint. -/
private theorem rotate_first (n : Nat) (positive : 0 < n) (s : Sign) :
    stair (n := n) 0 n (by omega) .positive ++ [letter 0 positive s] ≈ₐ
      band 0 (n-1) (by omega) s ++ stair (n := n) 0 n (by omega) .positive := by
  let a : BraidWord n := stair 1 (n-1) (by omega) .positive
  let x := letter 0 positive s
  let z := letter 0 positive .positive
  let delta : BraidWord n := stair 0 n (by omega) .positive
  have deltaForm : delta = a ++ [z] := by
    have count : 1+(n-1) = n := by omega
    have split := stair_split (n := n) 0 1 (n-1) (by omega : 0+(1+(n-1)) ≤ n) .positive
    simpa only [count,stair,letter,a,z] using split
  have core : [z,x] ≈ₐ [x,z] := by
    cases s
    · exact .refl _
    · exact (Equivalent.step (.cancel ⟨0,positive⟩ .positive)).trans
        (Equivalent.step (.cancel ⟨0,positive⟩ .negative)).symm
  have bandForm : a ++ [x] ++ inverse a ≈ₐ band 0 (n-1) (by omega) s :=
    band_from_lower 0 (n-1) (by omega) s
  change delta ++ [x] ≈ₐ band 0 (n-1) (by omega) s ++ delta
  calc
    _ ≈ₐ a ++ [x,z] := by
      rw [deltaForm]
      simpa only [List.append_assoc,List.append_nil,List.cons_append,List.nil_append] using core.context a []
    _ ≈ₐ a ++ [x] ++ (inverse a ++ a) ++ [z] := by
      simpa only [List.append_assoc,List.nil_append,List.cons_append] using
        (inverse_append_cancel a).symm.context (a ++ [x]) [z]
    _ ≈ₐ _ := by
      simpa only [deltaForm,List.append_assoc,List.nil_append] using bandForm.context [] delta

/-- Slide a band that meets strand zero past the Coxeter word. It becomes
a band ending on the last strand. -/
theorem rotate_band_first (length : Nat) (fits : 0+length < n) (s : Sign) :
    stair (n := n) 0 n (by omega) .positive ++ band 0 length fits s ≈ₐ
      band length (n-1-length) (by omega) s ++ stair (n := n) 0 n (by omega) .positive := by
  let v : BraidWord n := stair 1 length (by omega) .positive
  let lowered : BraidWord n := stair 0 length (by omega) .positive
  let upper : BraidWord n := stair length (n-1-length) (by omega) .positive
  let whole : BraidWord n := stair 0 (n-1) (by omega) .positive
  let delta : BraidWord n := stair 0 n (by omega) .positive
  let first : Crossing n := letter 0 (by omega) s
  let last : Crossing n := letter (n-1) (by omega) s
  have lowered_eq : v.map lowerGap = lowered := lower_stair (n := n) 1 length (by omega) (by decide) .positive
  have move1 : delta ++ v ≈ₐ lowered ++ delta := by
    have supported (c : Crossing n) (hc : c ∈ v) : 0 < c.index.val ∧ c.index.val < 0+n := by
      have h := mem_bounds hc
      omega
    have move := shift_supported_word 0 n (by omega) .positive v supported
    simpa only [lowered_eq,delta] using move
  have move2 : delta ++ inverse v ≈ₐ inverse lowered ++ delta := by
    have supported (c : Crossing n) (hc : c ∈ inverse v) : 0 < c.index.val ∧ c.index.val < 0+n := by
      have h := inverse_in_bounds v 1 (1+length) (fun d hd => mem_bounds hd) c hc
      omega
    have move := shift_supported_word 0 n (by omega) .positive (inverse v) supported
    simpa only [lower_inverse,lowered_eq,delta] using move
  have split : whole = upper ++ lowered := by
    have count : length+(n-1-length) = n-1 := by omega
    have h := stair_split (n := n) 0 length (n-1-length) (by omega : 0+(length+(n-1-length)) ≤ n) .positive
    simpa only [count,Nat.zero_add,whole,upper,lowered] using h
  have conjugated : lowered ++ band 0 (n-1) (by omega) s ++ inverse lowered ≈ₐ
      band length (n-1-length) (by omega) s := by
    simp only [band,Nat.zero_add]
    change lowered ++ (inverse whole ++ [last] ++ whole) ++ inverse lowered ≈ₐ
      inverse upper ++ [letter (length+(n-1-length)) (by omega) s] ++ upper
    rw [split,inverse_append]
    have index : letter (length+(n-1-length)) (by omega) s = last := by
      unfold last letter
      congr 1
      apply Fin.ext
      change length+(n-1-length) = n-1
      omega
    rw [index]
    calc
      _ ≈ₐ inverse upper ++ [last] ++ upper ++ lowered ++ inverse lowered := by
        simpa only [List.append_assoc,List.nil_append] using
          (append_inverse_cancel lowered).context [] (inverse upper ++ [last] ++ upper ++ lowered ++ inverse lowered)
      _ ≈ₐ _ := by
        simpa only [List.append_assoc,List.append_nil] using
          (append_inverse_cancel lowered).context (inverse upper ++ [last] ++ upper) []
  change delta ++ band 0 length fits s ≈ₐ _
  calc
    _ ≈ₐ delta ++ (v ++ [first] ++ inverse v) := by
      simpa only [List.append_nil] using (band_from_lower 0 length fits s).symm.context delta []
    _ ≈ₐ lowered ++ delta ++ [first] ++ inverse v := by
      simpa only [List.append_assoc,List.nil_append] using move1.context [] ([first] ++ inverse v)
    _ ≈ₐ lowered ++ band 0 (n-1) (by omega) s ++ delta ++ inverse v := by
      simpa only [List.append_assoc] using (rotate_first n (by omega) s).context lowered (inverse v)
    _ ≈ₐ lowered ++ band 0 (n-1) (by omega) s ++ inverse lowered ++ delta := by
      let front := lowered ++ band 0 (n-1) (by omega) s
      have step := move2.context front []
      simp only [List.append_nil,front,List.append_assoc] at step ⊢
      exact step
    _ ≈ₐ _ := by simpa only [List.nil_append] using conjugated.context [] delta

end Jones.BraidDualBand
