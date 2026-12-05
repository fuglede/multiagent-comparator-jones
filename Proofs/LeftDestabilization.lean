import Proofs.SignedArtinMoves

/-!
# Left stabilization in the right Markov presentation

The descending positive braid slides the shifted generators down one
index. It also conjugates the first generator to a conjugate of the
last generator. Together these moves realize a left stabilization
using the defining right stabilization.
-/

namespace Jones.LeftDestabilization

open SignedArtin

local infix:50 " ≈ₐ " => Equivalent
local infix:50 " ≈ₘ " => MarkovEquivalent
local instance : Trans MarkovEquivalent MarkovEquivalent MarkovEquivalent := ⟨MarkovEquivalent.trans⟩

/-- Add an unused strand at the left of a crossing. -/
def shiftCrossing (c : Crossing n) : Crossing (n+1) := ⟨c.index.succ, c.sign⟩

private def letter (k : Nat) (bound : k < n) (s : Sign) : Crossing n := ⟨⟨k, bound⟩, s⟩

/-- The positive word with indices descending from `m-1` to zero,
embedded in the braid on `n+1` strands. -/
private def descending (n : Nat) : (m : Nat) → m ≤ n → BraidWord n
  | 0, _ => []
  | k+1, h => letter k (by omega) .positive :: descending n k (by omega)

private theorem descending_below (n m : Nat) (hm : m ≤ n) :
    ∀ c ∈ descending n m hm, c.index.val < m := by
  induction m with
  | zero => simp [descending]
  | succ k ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.lt_succ_self k
    · have h := ih (by omega) c rest
      omega

private theorem descending_widen (n m : Nat) (hm : m ≤ n) :
    (descending n m hm).map Crossing.widen = descending (n+1) m (by omega) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [descending, List.map_cons, ih (by omega)]
    rfl

private theorem inverse_bound (word : BraidWord n) (k : Nat)
    (bound : ∀ c ∈ word, c.index.val < k) :
    ∀ c ∈ inverse word, c.index.val < k := by
  induction word with
  | nil => simp [inverse]
  | cons c tail ih =>
    intro d hd
    change d ∈ inverse tail ++ [_] at hd
    rcases List.mem_append.mp hd with rest | last
    · exact ih (fun x hx => bound x (List.mem_cons_of_mem _ hx)) d rest
    · cases List.mem_singleton.mp last
      exact bound c List.mem_cons_self

private theorem commute_word (word : BraidWord n) (c : Crossing n)
    (far : ∀ a ∈ word, a.index.val + 1 < c.index.val ∨ c.index.val + 1 < a.index.val) :
    word ++ [c] ≈ₐ c :: word := by
  induction word with
  | nil => exact .refl _
  | cons a tail ih =>
    have acrossTail := (ih (fun b hb => far b (List.mem_cons_of_mem _ hb))).context [a] []
    have acrossHead := (commute_signed a.index c.index a.sign c.sign
      (far a List.mem_cons_self)).context [] tail
    exact (by simpa using acrossTail : a :: (tail ++ [c]) ≈ₐ a :: c :: tail).trans acrossHead

private theorem slide_generator (n m : Nat) (hm : m ≤ n) (i : Nat) (hi : i + 1 < m) (s : Sign) :
    descending n m hm ++ [letter (i+1) (by omega) s] ≈ₐ
      letter i (by omega) s :: descending n m hm := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    by_cases last : i + 1 = m
    · subst m
      let top : Crossing n := letter (i+1) (by omega) .positive
      let lower : Crossing n := letter i (by omega) .positive
      let rest := descending n i (by omega)
      let src : Crossing n := letter (i+1) (by omega) s
      let dst : Crossing n := letter i (by omega) s
      change top :: lower :: (rest ++ [src]) ≈ₐ dst :: top :: lower :: rest
      have move := commute_word rest src (fun a ha => .inl (by
        have h := descending_below n i (by omega) a ha
        change a.index.val + 1 < i + 1
        omega))
      calc
        top :: lower :: (rest ++ [src]) ≈ₐ top :: lower :: src :: rest := by
          simpa using move.context [top, lower] []
        _ ≈ₐ dst :: top :: lower :: rest :=
          (slide_adjacent lower.index top.index s rfl).context [] rest
    · let top : Crossing n := letter m (by omega) .positive
      let src : Crossing n := letter (i+1) (by omega) s
      let dst : Crossing n := letter i (by omega) s
      let rest := descending n m (by omega)
      change top :: (rest ++ [src]) ≈ₐ dst :: top :: rest
      have step := ih (by omega) i (by omega)
      have commute := commute_signed top.index dst.index .positive s (.inr (by
        change i + 1 < m
        omega))
      calc
        top :: (rest ++ [src]) ≈ₐ top :: dst :: rest := by
          simpa using step.context [top] []
        _ ≈ₐ dst :: top :: rest := commute.context [] rest

private theorem slide_word (word : BraidWord n) :
    descending (n+1) (n+1) (by omega) ++ word.map shiftCrossing ≈ₐ
      word.map Crossing.widen ++ descending (n+1) (n+1) (by omega) := by
  let d := descending (n+1) (n+1) (by omega)
  induction word with
  | nil => simpa using Equivalent.refl d
  | cons c tail ih =>
    have hi := c.index.isLt
    have slide := slide_generator (n+1) (n+1) (by omega) c.index.val (by omega) c.sign
    have src : letter (c.index.val + 1) (by omega) c.sign = shiftCrossing c := by cases c; rfl
    have dst : letter c.index.val (by omega) c.sign = c.widen := by cases c; rfl
    rw [src, dst] at slide
    change d ++ shiftCrossing c :: tail.map shiftCrossing ≈ₐ
      c.widen :: (tail.map Crossing.widen ++ d)
    calc
      d ++ shiftCrossing c :: tail.map shiftCrossing ≈ₐ
          c.widen :: (d ++ tail.map shiftCrossing) := by
        simpa [d, List.append_assoc] using slide.context [] (tail.map shiftCrossing)
      _ ≈ₐ c.widen :: (tail.map Crossing.widen ++ d) := by
        simpa using ih.context [c.widen] []

private theorem conjugate_first (n m : Nat) (hm : m < n) (s : Sign) :
    descending n (m+1) (by omega) ++ [letter 0 (by omega) s] ++
        inverse (descending n (m+1) (by omega)) ≈ₐ
      inverse (descending n m (by omega)) ++ [letter m hm s] ++ descending n m (by omega) := by
  induction m with
  | zero =>
    let i : Fin n := ⟨0, hm⟩
    cases s
    · exact .step (.context [⟨i, .positive⟩] [] (.cancel i .positive))
    · exact .step (.context [] [⟨i, .negative⟩] (.cancel i .positive))
  | succ m ih =>
    let j : Fin n := ⟨m+1, hm⟩
    let i : Fin n := ⟨m, by omega⟩
    let top : Crossing n := ⟨j, .positive⟩
    let topInv : Crossing n := ⟨j, .negative⟩
    let lower : Crossing n := ⟨i, .positive⟩
    let lowerInv : Crossing n := ⟨i, .negative⟩
    let first : Crossing n := letter 0 (by omega) s
    let src : Crossing n := ⟨i, s⟩
    let dst : Crossing n := ⟨j, s⟩
    let e := descending n (m+1) (by omega)
    let rest := descending n m (by omega)
    have bound (a : Crossing n) (ha : a ∈ rest) : a.index.val < m :=
      descending_below n m (by omega) a ha
    have step : e ++ [first] ++ inverse e ≈ₐ inverse rest ++ [src] ++ rest := ih (by omega)
    have acrossInv := commute_word (inverse rest) top (fun a ha => .inl (by
      have h := inverse_bound rest m bound a ha
      change a.index.val + 1 < m + 1
      omega))
    have acrossRest := commute_word rest topInv (fun a ha => .inl (by
      have h := bound a ha
      change a.index.val + 1 < m + 1
      omega))
    change (top :: e) ++ [first] ++ (inverse e ++ [topInv]) ≈ₐ
      (inverse rest ++ [lowerInv]) ++ [dst] ++ (lower :: rest)
    have whole :
        [top] ++ (e ++ [first] ++ inverse e) ++ [topInv] ≈ₐ
          inverse rest ++ [lowerInv, dst, lower] ++ rest := by
      calc
        [top] ++ (e ++ [first] ++ inverse e) ++ [topInv] ≈ₐ
            [top] ++ (inverse rest ++ [src] ++ rest) ++ [topInv] :=
          step.context [top] [topInv]
        _ ≈ₐ [top] ++ inverse rest ++ [src, topInv] ++ rest := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
            acrossRest.context ([top] ++ inverse rest ++ [src]) []
        _ ≈ₐ inverse rest ++ [top, src, topInv] ++ rest := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            acrossInv.symm.context [] ([src, topInv] ++ rest)
        _ ≈ₐ inverse rest ++ [lowerInv, dst, lower] ++ rest :=
          (conjugate_adjacent i j s rfl).context (inverse rest) rest
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using whole

private theorem conjugated (x w : BraidWord n) :
    (⟨n, x ++ w ++ inverse x⟩ : Braid) ≈ₘ ⟨n, w⟩ := by
  have cycle := MarkovEquivalent.step (MarkovStep.cycle x (w ++ inverse x))
  have cancel := (inverse_append_cancel x).context w []
  exact (by simpa only [List.append_assoc] using cycle :
    (⟨n, x ++ w ++ inverse x⟩ : Braid) ≈ₘ ⟨n, w ++ inverse x ++ x⟩).trans
    (by simpa only [List.append_assoc, List.append_nil] using cancel.markov)

/-- Adding a leftmost strand and crossing it once is a Markov move
derived from the defining right stabilization. It works for either sign. -/
theorem left_stabilization (word : BraidWord n) (s : Sign) :
    MarkovEquivalent ⟨n+1, word.map shiftCrossing ++ [⟨0, s⟩]⟩ ⟨n, word⟩ := by
  let d := descending (n+1) (n+1) (by omega)
  let e := descending n n (by omega)
  let lifted := e.map Crossing.widen
  let shifted := word.map shiftCrossing
  let old := word.map Crossing.widen
  let first : Crossing (n+1) := ⟨0, s⟩
  let last : Crossing (n+1) := ⟨Fin.last n, s⟩
  have slide : d ++ shifted ≈ₐ old ++ d := slide_word word
  have band : d ++ [first] ++ inverse d ≈ₐ inverse lifted ++ [last] ++ lifted := by
    have step := conjugate_first (n+1) n (by omega) s
    rw [← descending_widen n n (by omega)] at step
    exact step
  calc
    (⟨n+1, shifted ++ [first]⟩ : Braid) ≈ₘ ⟨n+1, d ++ (shifted ++ [first]) ++ inverse d⟩ :=
      (conjugated d (shifted ++ [first])).symm
    _ ≈ₘ ⟨n+1, old ++ (d ++ [first] ++ inverse d)⟩ := by
      simpa only [List.append_assoc, List.nil_append] using (slide.context [] ([first] ++ inverse d)).markov
    _ ≈ₘ ⟨n+1, (old ++ inverse lifted ++ [last]) ++ lifted⟩ := by
      simpa only [List.append_assoc, List.append_nil] using (band.context old []).markov
    _ ≈ₘ ⟨n+1, (e ++ word ++ inverse e).map Crossing.widen ++ [last]⟩ := by
      have rotate := MarkovEquivalent.step (MarkovStep.cycle (old ++ inverse lifted ++ [last]) lifted)
      simpa only [List.map_append, ← inverse_map_widen, List.append_assoc, lifted, old] using rotate
    _ ≈ₘ ⟨n, e ++ word ++ inverse e⟩ :=
      .symm (.step (.stabilize _ s))
    _ ≈ₘ ⟨n, word⟩ := conjugated e word

private theorem exists_map_preimage (f : α → β) (xs : List β)
    (range : ∀ x ∈ xs, ∃ a, f a = x) : ∃ ys : List α, ys.map f = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x tail ih =>
    obtain ⟨a, ha⟩ := range x List.mem_cons_self
    obtain ⟨rest, hrest⟩ := ih (fun y hy => range y (List.mem_cons_of_mem _ hy))
    exact ⟨a :: rest, by simp [ha, hrest]⟩

private theorem count_map_injective [DecidableEq α] [DecidableEq β] {f : α → β}
    (injective : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).count (f a) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    by_cases h : x = a
    · simp [h, ih]
    · have h' : f x ≠ f a := fun e => h (injective e)
      simp [h, h', ih]

private theorem trim_outer (word : BraidWord (n+1)) (edge : Fin (n+1))
    (unique : (word.map Crossing.index).count edge = 1)
    (embed : Fin n → Fin (n+1)) (injective : Function.Injective embed)
    (range : ∀ i, i ≠ edge ↔ ∃ j, embed j = i)
    (sound : ∀ (w : BraidWord n) (s : Sign),
      MarkovEquivalent ⟨n+1, w.map (fun c => ⟨embed c.index, c.sign⟩) ++ [⟨edge, s⟩]⟩ ⟨n, w⟩) :
    ∃ (before after : BraidWord n) (s : Sign),
      word = before.map (fun c => ⟨embed c.index, c.sign⟩) ++
        ⟨edge, s⟩ :: after.map (fun c => ⟨embed c.index, c.sign⟩) ∧
      MarkovEquivalent ⟨n+1, word⟩ ⟨n, before ++ after⟩ ∧
      (before ++ after).length + 1 = word.length ∧
      ∀ i, ((before ++ after).map Crossing.index).count i = (word.map Crossing.index).count (embed i) := by
  have member : edge ∈ word.map Crossing.index := List.count_pos_iff.mp (by omega)
  obtain ⟨c, hc, index⟩ := List.mem_map.mp member
  obtain ⟨front, back, rfl⟩ := List.append_of_mem hc
  let rest := back ++ front
  have rotated :
      MarkovEquivalent ⟨n+1, front ++ c :: back⟩ ⟨n+1, rest ++ [c]⟩ := by
    simpa only [rest, List.append_assoc, List.cons_append, List.nil_append] using
      MarkovEquivalent.step (MarkovStep.cycle (front ++ [c]) back)
  have permutation : (rest ++ [c]).Perm (front ++ c :: back) := by
    simpa only [rest, List.append_assoc, List.cons_append, List.nil_append] using
      (List.perm_append_comm (l₁ := back) (l₂ := front ++ [c]))
  have counts (i : Fin (n+1)) :=
    (permutation.map Crossing.index).count_eq i
  have absent : edge ∉ rest.map Crossing.index := by
    apply List.count_eq_zero.mp
    have h := counts edge
    rw [unique] at h
    simpa only [List.map_append, List.map_cons, List.map_nil, List.count_append, index,
      List.count_cons_self, List.count_nil, Nat.zero_add, Nat.add_eq_right] using h
  let lift (a : Crossing n) : Crossing (n+1) := ⟨embed a.index, a.sign⟩
  have liftable (a : Crossing (n+1)) (ha : a ∈ rest) : ∃ d : Crossing n, lift d = a := by
    have different : a.index ≠ edge := fun h =>
      absent (List.mem_map.mpr ⟨a, ha, h⟩)
    obtain ⟨i, hi⟩ := (range a.index).1 different
    refine ⟨⟨i, a.sign⟩, ?_⟩
    cases a
    simp [lift, hi]
  obtain ⟨before, liftFront⟩ := exists_map_preimage lift front
    (fun c hc => liftable c (List.mem_append.mpr (.inr hc)))
  obtain ⟨after, liftBack⟩ := exists_map_preimage lift back
    (fun c hc => liftable c (List.mem_append.mpr (.inl hc)))
  have reembed : (after ++ before).map lift = rest := by
    simp only [rest, List.map_append, liftFront, liftBack]
  have crossEq : c = ⟨edge, c.sign⟩ := by cases c; simp_all
  refine ⟨before, after, c.sign, ?_, ?_, ?_, ?_⟩
  · change front ++ c :: back = before.map lift ++ ⟨edge, c.sign⟩ :: after.map lift
    rw [liftFront, liftBack, ← crossEq]
  · have step := sound (after ++ before) c.sign
    change MarkovEquivalent ⟨n+1, (after ++ before).map lift ++ [⟨edge, c.sign⟩]⟩
      ⟨n, after ++ before⟩ at step
    rw [reembed, ← crossEq] at step
    exact rotated.trans (step.trans (.step (.cycle after before)))
  · have length := congrArg List.length reembed
    simp only [rest, List.length_map, List.length_append, List.length_cons] at length ⊢
    omega
  · intro i
    have different : c.index ≠ embed i := fun h =>
      (range (embed i)).2 ⟨i, rfl⟩ (h.symm.trans index)
    calc
      ((before ++ after).map Crossing.index).count i =
          ((after ++ before).map Crossing.index).count i :=
        ((List.perm_append_comm (l₁ := before) (l₂ := after)).map Crossing.index).count_eq i
      _ = (((after ++ before).map Crossing.index).map embed).count (embed i) :=
        (count_map_injective injective _ _).symm
      _ = (rest.map Crossing.index).count (embed i) := by
        rw [← reembed, List.map_map, List.map_map]
        rfl
      _ = ((front ++ c :: back).map Crossing.index).count (embed i) := by
        simpa only [List.map_append, List.map_cons, List.map_nil, List.count_append,
          List.count_cons_of_ne different, List.count_nil, Nat.add_zero] using counts (embed i)

/-- Split the word at a singleton leftmost crossing and retain the
order of the other crossings in the destabilized word. -/
theorem trim_left_split (word : BraidWord (n+1)) (unique : (word.map Crossing.index).count 0 = 1) :
    ∃ (u v : BraidWord n) (s : Sign),
      word = u.map shiftCrossing ++ ⟨0, s⟩ :: v.map shiftCrossing ∧
      MarkovEquivalent ⟨n+1, word⟩ ⟨n, u ++ v⟩ ∧ (u ++ v).length + 1 = word.length ∧
      ∀ i, ((u ++ v).map Crossing.index).count i = (word.map Crossing.index).count i.succ := by
  refine trim_outer word 0 unique Fin.succ (fun _ _ h => Fin.succ_inj.mp h) ?_ left_stabilization
  intro i
  exact ⟨fun h => ⟨i.pred h, Fin.succ_pred i h⟩,
    fun ⟨j, h⟩ => h ▸ Fin.succ_ne_zero j⟩

/-- Split the word at a singleton rightmost crossing and retain the
order of the other crossings in the destabilized word. -/
theorem trim_right_split (word : BraidWord (n+1))
    (unique : (word.map Crossing.index).count (Fin.last n) = 1) :
    ∃ (u v : BraidWord n) (s : Sign),
      word = u.map Crossing.widen ++ ⟨Fin.last n, s⟩ :: v.map Crossing.widen ∧
      MarkovEquivalent ⟨n+1, word⟩ ⟨n, u ++ v⟩ ∧ (u ++ v).length + 1 = word.length ∧
      ∀ i, ((u ++ v).map Crossing.index).count i = (word.map Crossing.index).count i.castSucc := by
  refine trim_outer word (Fin.last n) unique Fin.castSucc
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin (n+1) => i.val) h)) ?_ (fun w s => .symm (.step (.stabilize w s)))
  intro i
  constructor
  · intro h
    have bound : i.val < n := by
      apply Classical.byContradiction
      exact fun he => h (Fin.eq_last_of_not_lt he)
    exact ⟨i.castLT bound, Fin.ext rfl⟩
  · rintro ⟨j, rfl⟩ h
    have same := congrArg Fin.val h
    change j.val = n at same
    have bound := j.isLt
    omega

/-- Remove a singleton leftmost crossing, with its exact length change. -/
theorem trim_left_with_length (word : BraidWord (n+1)) (unique : (word.map Crossing.index).count 0 = 1) :
    ∃ smaller : BraidWord n, MarkovEquivalent ⟨n+1, word⟩ ⟨n, smaller⟩ ∧
      smaller.length + 1 = word.length ∧
        ∀ i, (smaller.map Crossing.index).count i = (word.map Crossing.index).count i.succ := by
  obtain ⟨u, v, _, _, reduction, removed, counts⟩ := trim_left_split word unique
  exact ⟨u ++ v, reduction, removed, counts⟩

/-- Remove a singleton rightmost crossing, with its exact length change. -/
theorem trim_right_with_length (word : BraidWord (n+1))
    (unique : (word.map Crossing.index).count (Fin.last n) = 1) :
    ∃ smaller : BraidWord n, MarkovEquivalent ⟨n+1, word⟩ ⟨n, smaller⟩ ∧
      smaller.length + 1 = word.length ∧
        ∀ i, (smaller.map Crossing.index).count i = (word.map Crossing.index).count i.castSucc := by
  obtain ⟨u, v, _, _, reduction, removed, counts⟩ := trim_right_split word unique
  exact ⟨u ++ v, reduction, removed, counts⟩

/-- Trim singleton generators outside an interval while preserving any
reflexive, transitive relation respected by the two order-preserving trims. -/
theorem reduce_interval_preserving (relation : Braid → Braid → Prop)
    (refl : ∀ b, relation b b) (trans : ∀ a b c, relation a b → relation b c → relation a c)
    (trimLeft : ∀ {g} (u v : BraidWord g) (s : Sign),
      relation ⟨g+1, u.map shiftCrossing ++ ⟨0, s⟩ :: v.map shiftCrossing⟩ ⟨g, u ++ v⟩)
    (trimRight : ∀ {g} (u v : BraidWord g) (s : Sign),
      relation ⟨g+1, u.map Crossing.widen ++ ⟨Fin.last g, s⟩ :: v.map Crossing.widen⟩ ⟨g, u ++ v⟩)
    (word : BraidWord n) (start width : Nat) (fits : start + width ≤ n)
    (unique : ∀ i : Fin n, i.val < start ∨ start + width ≤ i.val →
      (word.map Crossing.index).count i = 1) :
    ∃ smaller : BraidWord width, MarkovEquivalent ⟨n, word⟩ ⟨width, smaller⟩ ∧
      relation ⟨n, word⟩ ⟨width, smaller⟩ ∧ smaller.length + (n - width) = word.length := by
  induction n generalizing start with
  | zero =>
    have h : width = 0 := by omega
    subst width
    exact ⟨word, .refl _, refl _, by simp⟩
  | succ n ih =>
    by_cases whole : width = n+1
    · subst width
      exact ⟨word, .refl _, refl _, by simp⟩
    by_cases left : start = 0
    · subst start
      obtain ⟨u, v, s, shape, reduction, removed, counts⟩ :=
        trim_right_split word (unique (Fin.last n) (.inr (by
          change 0 + width ≤ n
          omega)))
      have preserved : relation ⟨n+1, word⟩ ⟨n, u ++ v⟩ := by
        rw [shape]
        exact trimRight u v s
      obtain ⟨small, rest, maintain, kept⟩ := ih (u ++ v) 0 (by omega) (fun i outer => by
        rw [counts i]
        exact unique i.castSucc outer)
      exact ⟨small, reduction.trans rest, trans _ _ _ preserved maintain, by omega⟩
    · obtain ⟨u, v, s, shape, reduction, removed, counts⟩ :=
        trim_left_split word (unique 0 (.inl (by change 0 < start; omega)))
      have preserved : relation ⟨n+1, word⟩ ⟨n, u ++ v⟩ := by
        rw [shape]
        exact trimLeft u v s
      obtain ⟨small, rest, maintain, kept⟩ := ih (u ++ v) (start - 1) (by omega) (fun i outer => by
        rw [counts i]
        apply unique
        change i.val + 1 < start ∨ start + width ≤ i.val + 1
        omega)
      exact ⟨small, reduction.trans rest, trans _ _ _ preserved maintain, by omega⟩

/-- If every generator outside an interval occurs once, the closure has a
Markov-equivalent braid with exactly as many gaps as the interval has indices. -/
theorem reduce_interval_with_length (word : BraidWord n) (start width : Nat) (fits : start + width ≤ n)
    (unique : ∀ i : Fin n, i.val < start ∨ start + width ≤ i.val →
      (word.map Crossing.index).count i = 1) :
    ∃ smaller : BraidWord width, MarkovEquivalent ⟨n, word⟩ ⟨width, smaller⟩ ∧
      smaller.length + (n - width) = word.length := by
  obtain ⟨small, reduction, _, kept⟩ := reduce_interval_preserving (fun _ _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    word start width fits unique
  exact ⟨small, reduction, kept⟩

/-- A unique crossing of the leftmost generator can be destabilized.
The narrower word retains all the other generator multiplicities. -/
theorem trim_left (word : BraidWord (n+1)) (unique : (word.map Crossing.index).count 0 = 1) :
    ∃ smaller : BraidWord n, MarkovEquivalent ⟨n+1, word⟩ ⟨n, smaller⟩ ∧
      ∀ i, (smaller.map Crossing.index).count i = (word.map Crossing.index).count i.succ := by
  obtain ⟨smaller, reduction, _, counts⟩ := trim_left_with_length word unique
  exact ⟨smaller, reduction, counts⟩

/-- A unique crossing of the rightmost generator can be destabilized.
The narrower word retains all the other generator multiplicities. -/
theorem trim_right (word : BraidWord (n+1))
    (unique : (word.map Crossing.index).count (Fin.last n) = 1) :
    ∃ smaller : BraidWord n, MarkovEquivalent ⟨n+1, word⟩ ⟨n, smaller⟩ ∧
      ∀ i, (smaller.map Crossing.index).count i = (word.map Crossing.index).count i.castSucc := by
  obtain ⟨smaller, reduction, _, counts⟩ := trim_right_with_length word unique
  exact ⟨smaller, reduction, counts⟩

/-- If every generator outside an interval occurs once, the closure has a
Markov-equivalent braid with exactly as many gaps as the interval has indices. -/
theorem reduce_interval (word : BraidWord n) (start width : Nat) (fits : start + width ≤ n)
    (unique : ∀ i : Fin n, i.val < start ∨ start + width ≤ i.val →
      (word.map Crossing.index).count i = 1) :
    ∃ smaller : BraidWord width, MarkovEquivalent ⟨n, word⟩ ⟨width, smaller⟩ := by
  obtain ⟨smaller, reduction, _⟩ := reduce_interval_with_length word start width fits unique
  exact ⟨smaller, reduction⟩

end Jones.LeftDestabilization
