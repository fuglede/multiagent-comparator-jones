import Proofs.BoundaryMatchingTransfer
import Proofs.CoxeterClosureComponents
import Proofs.DistantResolution
import Proofs.ResolutionThreeRoutings
import Proofs.TemperleyLiebCaps

/-!
A Markov trace on cap words at loop value zero is determined by the
one-strand trace and right-extension rules. Words reduce to zero, a word
on the smaller width, or a smaller-width word on each side of the
rightmost generator.
-/

namespace Jones.TemperleyLiebZero

abbrev Word (n : Nat) := List (Fin n)

/-- Add a prefix and suffix to a diagram word or preserve zero. -/
def inContext (front back : Word n) (w : Option (Word n)) : Option (Word n) :=
  w.map fun u => front ++ u ++ back

/-- Temperley–Lieb relations at loop value zero. Only the sandwich with
the higher generator on the outside is needed for trace uniqueness. -/
inductive Rel (n : Nat) : Option (Word n) → Option (Word n) → Prop where
  | refl (a) : Rel n a a
  | symm (r : Rel n a b) : Rel n b a
  | trans (r : Rel n a b) (s : Rel n b c) : Rel n a c
  | square (i : Fin n) : Rel n (some [i,i]) none
  | commute (i j : Fin n) (apart : i.val+1 < j.val ∨ j.val+1 < i.val) :
      Rel n (some [i,j]) (some [j,i])
  | sandwich (i j : Fin n) (adjacent : j.val+1 = i.val) :
      Rel n (some [i,j,i]) (some [i])
  | context (front back : Word n) (r : Rel n a b) :
      Rel n (inContext front back a) (inContext front back b)

def widen (a : Word n) : Word (n+1) := a.map Fin.castSucc

private theorem widen_append (a b : Word n) : widen (a++b) = widen a ++ widen b := List.map_append

private theorem Rel.liftWidth {a b : Option (Word n)} (r : Rel n a b) :
    Rel (n+1) (a.map widen) (b.map widen) := by
  induction r with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | square i => exact .square i.castSucc
  | commute i j sep => exact .commute i.castSucc j.castSucc sep
  | sandwich i j adj => exact .sandwich i.castSucc j.castSucc adj
  | context front back r ih =>
    have layout (w : Option (Word n)) :
        (inContext front back w).map widen = inContext (widen front) (widen back) (w.map widen) := by
      cases w <;> simp only [inContext, Option.map_none, Option.map_some, widen_append]
    rw [layout, layout]
    exact .context _ _ ih

private theorem Rel.prefix (front : Word n) (r : Rel n (some u) (some v)) :
    Rel n (some (front++u)) (some (front++v)) := by
  simpa only [inContext, Option.map_some, List.append_nil] using r.context front []

private theorem Rel.prefix_zero (front : Word n) (r : Rel n (some u) none) :
    Rel n (some (front++u)) none := by
  simpa only [inContext, Option.map_some, Option.map_none, List.append_nil] using r.context front []

private theorem commute_word (i : Fin n) (w : Word n)
    (apart : ∀ j ∈ w, i.val+1 < j.val ∨ j.val+1 < i.val) :
    Rel n (some ([i]++w)) (some (w++[i])) := by
  induction w with
  | nil => exact .refl _
  | cons j w ih =>
    have swap := (Rel.commute i j (apart j List.mem_cons_self)).context [] w
    have move := (ih (fun k hk => apart k (List.mem_cons_of_mem j hk))).prefix [j]
    simpa only [inContext, Option.map_some, List.nil_append, List.append_assoc,
      List.singleton_append, List.cons_append] using Rel.trans swap move

private def top (n : Nat) : Fin (n+1) := Fin.last n

private def middle (a b : Word n) : Word (n+1) := widen a ++ [top n] ++ widen b

private theorem commute_outer (a : Word n) :
    Rel (n+2) (some ([top (n+1)] ++ widen (widen a))) (some (widen (widen a) ++ [top (n+1)])) := by
  apply commute_word
  intro j hj
  obtain ⟨k, hk, same⟩ := List.mem_map.mp hj
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hk
  subst j
  have bound := l.isLt
  right
  change l.val+1 < n+1
  omega

private theorem substitute_between_caps (n : Nat) (a b : Word n) {u : Word (n+1)}
    (h : Rel (n+1) (some u) (some (widen a))) :
    Rel (n+1) (some ([top n] ++ u ++ [top n] ++ widen b))
      (some ([top n] ++ widen a ++ [top n] ++ widen b)) := by
  simpa only [inContext, Option.map_some, List.append_assoc] using
    h.context [top n] ([top n] ++ widen b)

private theorem push_through_lower (a : Word n) (b : Word (n+1)) :
    Rel (n+2) (some ([top (n+1)] ++ widen (widen a) ++ [top (n+1)] ++ widen b)) none := by
  have commute : Rel (n+2) (some ([top (n+1)] ++ widen (widen a) ++ [top (n+1)] ++ widen b))
      (some (widen (widen a) ++ [top (n+1),top (n+1)] ++ widen b)) := by
    simpa only [inContext, Option.map_some, List.nil_append, List.append_assoc,
      List.singleton_append, List.cons_append] using
      (commute_outer a).context [] ([top (n+1)] ++ widen b)
  exact commute.trans ((Rel.square (top (n+1))).context (widen (widen a)) (widen b))

private theorem push_through_middle (a b : Word n) (c : Word (n+1)) :
    Rel (n+2) (some ([top (n+1)] ++ widen (middle a b) ++ [top (n+1)] ++ widen c))
      (some (middle (widen a) (widen b++c))) := by
  let i := top (n+1)
  let j := (top n).castSucc
  let l := widen (widen a)
  let r := widen (widen b)
  let t := widen c
  have first : Rel (n+2) (some ([i]++l++[j]++r++[i]++t))
      (some (l++[i]++[j]++r++[i]++t)) := by
    simpa only [inContext, Option.map_some, List.nil_append, List.append_assoc] using
      (commute_outer a).context [] ([j]++r++[i]++t)
  have second : Rel (n+2) (some (l++[i]++[j]++r++[i]++t))
      (some (l++[i]++[j]++[i]++r++t)) := by
    simpa only [inContext, Option.map_some, List.append_assoc] using
      ((commute_outer b).symm).context (l++[i]++[j]) t
  have last : Rel (n+2) (some (l++[i]++[j]++[i]++r++t))
      (some (l++[i]++r++t)) := by
    simpa only [inContext, Option.map_some, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using (Rel.sandwich i j rfl).context l (r++t)
  have expand : widen (middle a b) = l++[j]++r := by
    simp only [middle, widen_append]
    rfl
  rw [expand, middle, widen_append]
  simpa only [List.append_assoc] using first.trans (second.trans last)

/-- The result of reducing the word at its rightmost strand. -/
inductive RightReduction (n : Nat) where
  | zero
  | lower (a : Word n)
  | upper (a b : Word n)

def RightReduction.word : RightReduction n → Option (Word (n+1))
  | .zero => none
  | .lower a => some (widen a)
  | .upper a b => some (middle a b)

private def prependAtOneGap : RightReduction 0 → RightReduction 0
  | .zero | .upper _ _ => .zero
  | .lower _ => .upper [] []

private def liftMiddle (back : Word (n+1)) : RightReduction n → RightReduction (n+1)
  | .zero | .lower _ => .zero
  | .upper l r => .upper (widen l) (widen r ++ back)

private def prepend (reduceSmaller : Word (n+1) → RightReduction n)
    (i : Fin (n+2)) (rest : RightReduction (n+1)) : RightReduction (n+1) :=
  Fin.lastCases
    (match rest with
      | .zero => .zero
      | .lower a => .upper [] a
      | .upper a b => liftMiddle b (reduceSmaller a))
    (fun j =>
      match rest with
      | .zero => .zero
      | .lower a => .lower (j :: a)
      | .upper a b => .upper (j :: a) b)
    i

/-- Reduce using only the two neighboring widths. -/
def reduceRight : (n : Nat) → Word (n+1) → RightReduction n
  | 0 => fun w => w.foldr (fun _ rest => prependAtOneGap rest) (.lower [])
  | n+1 => fun w => w.foldr (prepend (reduceRight n)) (.lower [])

private theorem empty_zero_word (a : Word 0) : a = [] := by
  cases a with
  | nil => rfl
  | cons i _ => exact Fin.elim0 i

/-- The computed word is related to the input by the zero-loop
Temperley–Lieb relations. -/
theorem reduceRight_correct (n : Nat) (w : Word (n+1)) :
    Rel (n+1) (some w) (reduceRight n w).word := by
  induction n with
  | zero =>
    induction w with
    | nil => exact .refl _
    | cons i w ih =>
      have iTop : i = top 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      change Rel 1 (some (top 0::w)) (prependAtOneGap (reduceRight 0 w)).word
      cases h : reduceRight 0 w with
      | zero => rw [h] at ih; exact ih.prefix_zero [top 0]
      | lower a =>
        rw [h, empty_zero_word a] at ih
        exact ih.prefix [top 0]
      | upper a b =>
        rw [h, empty_zero_word a, empty_zero_word b] at ih
        exact (ih.prefix [top 0]).trans (.square _)
  | succ n ih =>
    induction w with
    | nil => exact .refl _
    | cons i w iw =>
      change Rel (n+2) (some (i::w)) (prepend (reduceRight n) i (reduceRight (n+1) w)).word
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [prepend, Fin.lastCases_last]
        cases state : reduceRight (n+1) w with
        | zero =>
          rw [state] at iw
          exact iw.prefix_zero [top (n+1)]
        | lower a =>
          rw [state] at iw
          exact iw.prefix [top (n+1)]
        | upper a b =>
          rw [state] at iw
          have start := iw.prefix [top (n+1)]
          have replace := ih a
          change Rel (n+2) (some (top (n+1)::w)) (liftMiddle b (reduceRight n a)).word
          cases reduced : reduceRight n a with
          | zero =>
            rw [reduced] at replace
            have rest := replace.liftWidth.context [top (n+1)] ([top (n+1)] ++ widen b)
            exact start.trans (by
              simpa only [liftMiddle, RightReduction.word, inContext, Option.map_some, Option.map_none, middle, List.append_assoc] using rest)
          | lower l =>
            rw [reduced] at replace
            have rest := substitute_between_caps (n+1) (widen l) b replace.liftWidth
            refine start.trans (Rel.trans ?_ (push_through_lower l b))
            simpa only [middle, List.append_assoc] using rest
          | upper l r =>
            rw [reduced] at replace
            have rest := substitute_between_caps (n+1) (middle l r) b replace.liftWidth
            refine start.trans (Rel.trans ?_ (push_through_middle l r b))
            simpa only [middle, List.append_assoc] using rest
      · simp only [prepend, Fin.lastCases_castSucc]
        cases state : reduceRight (n+1) w with
        | zero => rw [state] at iw; exact iw.prefix_zero [j.castSucc]
        | lower a => rw [state] at iw; exact iw.prefix [j.castSucc]
        | upper a b => rw [state] at iw; exact iw.prefix [j.castSucc]

/-- The properties of an unnormalized one-circle closure trace at loop
value zero. The width counts gaps, so width zero is one strand. -/
structure ClosureTrace (R : Type) [Zero R] [One R] where
  trace : (n : Nat) → Option (Word n) → R
  zero (n : Nat) : trace n none = 0
  respects (n : Nat) {a b : Option (Word n)} : Rel n a b → trace n a = trace n b
  first : trace 0 (some []) = 1
  unused (a : Word n) : trace (n+1) (some (widen a)) = 0
  capped (a b : Word n) : trace (n+1) (some (widen a ++ [Fin.last n] ++ widen b)) = trace n (some (b++a))

/-- The local Temperley–Lieb relations and the right-extension rules
determine the trace on every cap word. -/
theorem ClosureTrace.unique [Zero R] [One R] (a b : ClosureTrace R) (n : Nat) (w : Word n) :
    a.trace n (some w) = b.trace n (some w) := by
  induction n with
  | zero =>
    cases w with
    | nil => rw [a.first, b.first]
    | cons i _ => exact Fin.elim0 i
  | succ n ih =>
    have r := reduceRight_correct n w
    rw [a.respects _ r, b.respects _ r]
    cases reduceRight n w with
    | zero => rw [RightReduction.word, a.zero, b.zero]
    | lower u => rw [RightReduction.word, a.unused, b.unused]
    | upper u v => rw [RightReduction.word, middle, top, a.capped, b.capped, ih]

open TemperleyLiebCaps
open StabilizationSmoothing (Rows)

/-- Turn each generator into a cap and cup in the closed smoothing graph. -/
def capRows (w : Word n) : Rows n := w.map cap

private theorem capRows_append (a b : Word n) : capRows (a++b) = capRows a++capRows b :=
  List.map_append

/-- Widening a cap word adds an unused strand to every row. -/
theorem capRows_widen (w : Word n) :
    capRows (widen w) = (capRows w).map StabilizationSmoothing.widenRow := by
  simp only [capRows, widen, List.map_map, Function.comp_def, cap, StabilizationSmoothing.widenRow]

/-- At loop value zero only closures with one circle contribute. -/
def oneCircle (R : Type) [Zero R] [One R] (n : Nat) : Option (Word n) → R
  | none => 0
  | some w => if componentCount (capRows w) = 1 then 1 else 0

private theorem context_assoc (a b c d : Word n) (x : Option (Word n)) :
    inContext a d (inContext b c x) = inContext (a++b) (c++d) x := by
  cases x <;> simp only [inContext, Option.map_none, Option.map_some, List.append_assoc]

private theorem oneCircle_respects (R : Type) [Zero R] [One R] {a b : Option (Word n)}
    (r : Rel n a b) (front back : Word n) :
    oneCircle R n (inContext front back a) = oneCircle R n (inContext front back b) := by
  induction r generalizing front back with
  | refl => rfl
  | symm _ ih => exact (ih front back).symm
  | trans _ _ left right => exact (left front back).trans (right front back)
  | square i =>
    have rotated := componentCount_cycle (capRows front) ([cap i,cap i] ++ capRows back)
    have count :
        componentCount (capRows front ++ [cap i,cap i] ++ capRows back) =
        componentCount (cap i :: capRows back ++ capRows front)+1 := by
      rw [List.append_assoc, rotated]
      exact cap_square i (capRows back++capRows front)
    have positive := ResolutionThreeRoutings.componentCount_positive (cap i :: capRows back ++ capRows front)
    have noOne : componentCount (capRows front ++ [cap i,cap i] ++ capRows back) ≠ 1 := by
      rw [count]
      omega
    simp only [inContext, Option.map_some, Option.map_none, oneCircle, capRows_append,
      show capRows [i,i] = [cap i,cap i] from rfl, noOne, ite_false]

  | commute i j sep =>
    have count := DistantResolution.componentCount_commute (capRows front) (capRows back) (cap i) (cap j) sep
    simp only [inContext, Option.map_some, oneCircle, capRows, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append] at count ⊢
    rw [count]
  | sandwich i j adjacent =>
    have left := componentCount_cycle (capRows front) ([cap i,cap j,cap i] ++ capRows back)
    have right := componentCount_cycle (capRows front) ([cap i] ++ capRows back)
    have middle := cap_sandwich_right i j adjacent (capRows back++capRows front)
    simp only [inContext, Option.map_some, oneCircle, capRows, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append] at left right middle ⊢
    rw [left, right, middle]
  | context a b _ ih =>
    rw [context_assoc, context_assoc]
    exact ih _ _

/-- A single cap on the right preserves the closure count of the narrower word. -/
theorem capped_count (a b : Word n) :
    componentCount (capRows (widen a ++ [Fin.last n] ++ widen b)) =
      componentCount (capRows (b++a)) := by
  have shift := componentCount_cycle
    ((capRows a).map StabilizationSmoothing.widenRow ++ [cap (Fin.last n)])
    ((capRows b).map StabilizationSmoothing.widenRow)
  change componentCount (capRows (widen a ++ [Fin.last n] ++ widen b)) = _
  rw [show capRows (widen a ++ [Fin.last n] ++ widen b) =
    (capRows a).map StabilizationSmoothing.widenRow ++ [cap (Fin.last n)] ++
      (capRows b).map StabilizationSmoothing.widenRow by
    simp only [capRows_append, capRows_widen]; rfl]
  rw [shift, ← List.append_assoc, ← List.map_append, ← capRows_append]
  exact StabilizationSmoothing.componentCount_stabilize_capCup _

/-- The actual closed smoothing graph satisfies the zero-loop trace
relations at every width. -/
def smoothingTrace (R : Type) [Zero R] [One R] : ClosureTrace R where
  trace := oneCircle R
  zero _ := rfl
  respects := by
    intro n a b r
    have sound := oneCircle_respects R r [] []
    cases a <;> cases b <;> simp [inContext] at sound ⊢ <;> exact sound
  first := by
    change (if componentCount (capRows ([] : Word 0)) = 1 then (1 : R) else 0) = 1
    exact ite_eq_left (by decide +kernel)
  unused w := by
    have positive := ResolutionThreeRoutings.componentCount_positive (capRows w)
    simp only [oneCircle, capRows_widen, componentCount_widen]
    exact ite_eq_right (by omega)
  capped a b := by simp only [oneCircle, capped_count]

/-- Any trace satisfying the Temperley–Lieb and cap stabilization laws
computes the actual one-circle closure count at every width. -/
theorem ClosureTrace.eq_oneCircle [Zero R] [One R] (a : ClosureTrace R) (n : Nat) (w : Word n) :
    a.trace n (some w) = if componentCount (capRows w) = 1 then 1 else 0 :=
  a.unique (smoothingTrace R) n w

/-- The one-circle indicator computed by right reductions, with no
precomputed diagram tables. -/
def oneCircleIndicator : (n : Nat) → Word n → Nat
  | 0, _ => 1
  | n+1, w =>
    match reduceRight n w with
    | .zero | .lower _ => 0
    | .upper a b => oneCircleIndicator n (b++a)

/-- The computed indicator agrees with the closed smoothing graph. -/
theorem oneCircleIndicator_correct (n : Nat) (w : Word n) :
    oneCircleIndicator n w = if componentCount (capRows w) = 1 then 1 else 0 := by
  let trace := smoothingTrace Nat
  change _ = trace.trace n (some w)
  induction n with
  | zero =>
    rw [empty_zero_word w, trace.first]
    rfl
  | succ n ih =>
    rw [oneCircleIndicator, trace.respects _ (reduceRight_correct n w)]
    cases reduceRight n w with
    | zero => rw [RightReduction.word, trace.zero]
    | lower a => rw [RightReduction.word, trace.unused]
    | upper a b =>
      rw [RightReduction.word, middle, top, trace.capped]
      exact ih (b++a)

private def reductionValue (R : Type) [Zero R] [One R] (n : Nat) : Option (Word n) → R
  | none => 0
  | some w => if oneCircleIndicator n w = 1 then 1 else 0

private theorem reductionValue_eq (R : Type) [Zero R] [One R] (n : Nat) (w : Option (Word n)) :
    reductionValue R n w = oneCircle R n w := by
  cases w with
  | none => rfl
  | some w =>
    simp only [reductionValue, oneCircle, oneCircleIndicator_correct]
    split <;> simp

/-- A computable closure trace obtained by the cap-word reductions. -/
def reductionTrace (R : Type) [Zero R] [One R] : ClosureTrace R where
  trace := reductionValue R
  zero _ := rfl
  respects := by
    intro n a b r
    simp only [reductionValue_eq]
    exact (smoothingTrace R).respects n r
  first := reductionValue_eq R 0 (some []) |>.trans (smoothingTrace R).first
  unused w := by
    rw [reductionValue_eq]
    exact (smoothingTrace R).unused w
  capped u v := by
    simp only [reductionValue_eq]
    exact (smoothingTrace R).capped u v

open BoundaryMatchingTransfer (Smoothing smoothingRows)

/-- Interpret the two bracket row kinds as cap-selection bits. -/
def smoothingOfRow (r : Fin n × Routing) : Smoothing n :=
  (r.1, match r.2 with | .capCup => true | _ => false)

theorem smoothingRows_of_rows (rows : Rows n) (valid : ∀ r ∈ rows, r.2 ≠ .crossed) :
    smoothingRows (rows.map smoothingOfRow) = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨i, route⟩ := r
    have tail := ih (fun row mem => valid row (List.mem_cons_of_mem _ mem))
    have head := valid (i,route) List.mem_cons_self
    cases route
    · exact (head rfl).elim
    · exact congrArg ((i,Routing.vertical) :: ·) tail
    · exact congrArg ((i,Routing.capCup) :: ·) tail

theorem bracketStates_smoothing {w : BraidWord n} {state : Rows n × Int}
    (mem : state ∈ bracketStates w) : ∀ r ∈ state.1, r.2 ≠ .crossed := by
  induction w generalizing state with
  | nil =>
    simp only [bracketStates, List.mem_singleton] at mem
    subst state
    simp
  | cons c w ih =>
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨rows,e⟩ := p
    have valid := ih hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals
      intro r hr
      rcases List.mem_cons.mp hr with rfl | rest
      · intro clash; cases clash
      · exact valid r rest

/-- Record just the caps of a smoothing word in their original order. -/
def selectedCaps (rows : List (Smoothing n)) : Word n :=
  rows.filterMap fun (i, isCap) => if isCap then some i else none

private theorem componentCount_vertical_context (front back : Rows n) (i : Fin n) :
    componentCount (front ++ (i,.vertical) :: back) = componentCount (front ++ back) := by
  rw [componentCount_cycle front ((i,.vertical) :: back), List.cons_append,
    SmoothingBlockReduction.componentCount_vertical_cons, componentCount_cycle back front]

/-- Vertical smoothing rows leave the closure count unchanged in any prefix. -/
theorem selectedCaps_count (rows : List (Smoothing n)) (front : Rows n) :
    componentCount (front ++ capRows (selectedCaps rows)) =
      componentCount (front ++ smoothingRows rows) := by
  induction rows generalizing front with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨index,b⟩ := row
    cases b
    · simp only [selectedCaps, List.filterMap_cons, Bool.false_eq_true, ite_false,
        smoothingRows, List.map_cons, BoundaryMatchingTransfer.Smoothing.routing]
      rw [componentCount_vertical_context]
      exact ih front
    · have h := ih (front ++ [cap index])
      simpa only [selectedCaps, List.filterMap_cons, ite_true, smoothingRows, List.map_cons,
        BoundaryMatchingTransfer.Smoothing.routing, capRows, cap, List.append_assoc,
        List.singleton_append] using h

/-- On any smoothing word, a compatible operator trace computes the
one-circle contribution by reading just the selected cap generators. -/
theorem ClosureTrace.eq_oneCircle_smoothing [Zero R] [One R] (a : ClosureTrace R)
    (rows : List (Smoothing n)) :
    a.trace n (some (selectedCaps rows)) = if componentCount (smoothingRows rows) = 1 then 1 else 0 := by
  rw [a.eq_oneCircle]
  have count := selectedCaps_count rows []
  rw [List.nil_append, List.nil_append] at count
  rw [count]

end Jones.TemperleyLiebZero
