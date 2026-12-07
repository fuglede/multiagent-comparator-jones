import Proofs.TemperleyLiebZeroTrace

/-! Right reduction of cap words with the circle count retained.
A rightmost generator can be eliminated or isolated as a single cap;
any circles created by the reductions are accumulated separately. -/

namespace Jones.TemperleyLiebLoop

open TemperleyLiebZero (Word widen capRows capRows_widen capped_count)
open TemperleyLiebCaps
open StabilizationSmoothing (Rows)

/-- A cap-word reduction together with the number of isolated circles. -/
inductive Reduce (n : Nat) : Word n → Word n → Nat → Prop where
  | refl (a : Word n) : Reduce n a a 0
  | next {a b c : Word n} {u v : Nat} :
      Reduce n a b u → Reduce n b c v → Reduce n a c (u+v)
  | square (i : Fin n) : Reduce n [i,i] [i] 1
  | commute (i j : Fin n) (apart : i.val+1 < j.val ∨ j.val+1 < i.val) :
      Reduce n [i,j] [j,i] 0
  | sandwich (i j : Fin n) (adjacent : j.val+1 = i.val) :
      Reduce n [i,j,i] [i] 0
  | context (front back : Word n) {a b : Word n} {k : Nat} (step : Reduce n a b k) :
      Reduce n (front ++ a ++ back) (front ++ b ++ back) k

private theorem Reduce.liftWidth {a b : Word n} {k : Nat} (step : Reduce n a b k) :
    Reduce (n+1) (widen a) (widen b) k := by
  induction step with
  | refl => exact .refl _
  | next _ _ left right => exact left.next right
  | square i => exact .square i.castSucc
  | commute i j sep => exact .commute i.castSucc j.castSucc sep
  | sandwich i j adjacent => exact .sandwich i.castSucc j.castSucc adjacent
  | context front back _ ih =>
    simpa only [TemperleyLiebZero.widen,List.map_append] using ih.context (widen front) (widen back)

private theorem capRows_append (a b : Word n) : capRows (a ++ b) = capRows a ++ capRows b := List.map_append

private theorem rotateCount (front : Word n) (block : Word n) (back : Rows n) :
    componentCount (capRows front ++ capRows block ++ back) =
      componentCount (capRows block ++ back ++ capRows front) := by
  simpa only [List.append_assoc] using componentCount_cycle (capRows front) (capRows block ++ back)

/-- Closed smoothing counts respect a reduction in any context. -/
theorem Reduce.count {a b : Word n} {k : Nat} (step : Reduce n a b k) (front : Word n) (back : Rows n) :
    componentCount (capRows (front ++ a) ++ back) =
      componentCount (capRows (front ++ b) ++ back)+k := by
  induction step generalizing front back with
  | refl => simp
  | next _ _ first second => rw [first front back,second front back]; omega
  | square i =>
    simp only [capRows_append]
    rw [rotateCount front [i,i] back,rotateCount front [i] back]
    exact cap_square i (back ++ capRows front)
  | commute i j sep =>
    simp only [capRows,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,Nat.add_zero]
    exact DistantResolution.componentCount_commute (capRows front) back (cap i) (cap j) sep
  | sandwich i j adjacent =>
    simp only [capRows_append,Nat.add_zero]
    rw [rotateCount front [i,j,i] back,rotateCount front [i] back]
    exact cap_sandwich_right i j adjacent (back ++ capRows front)
  | context before after _ ih =>
    simpa only [capRows,List.map_append,List.append_assoc] using ih (front ++ before) (capRows after ++ back)

/-- A right-reduced cap word either avoids the outer generator or
contains it exactly once. -/
inductive RightForm (n : Nat) where
  | lower (a : Word n)
  | upper (a b : Word n)

def RightForm.word : RightForm n → Word (n+1)
  | .lower a => widen a
  | .upper a b => widen a ++ [Fin.last n] ++ widen b

private def prependOne (state : Nat × RightForm 0) : Nat × RightForm 0 :=
  match state with
  | (loops,.lower _) => (loops,.upper [] [])
  | (loops,.upper _ _) => (loops+1,.upper [] [])

private def prepend (inner : Word (n+1) → Nat × RightForm n)
    (i : Fin (n+2)) (state : Nat × RightForm (n+1)) : Nat × RightForm (n+1) :=
  Fin.lastCases
    (match state with
      | (loops,.lower a) => (loops,.upper [] a)
      | (loops,.upper a b) =>
        match inner a with
        | (extra,.lower l) => (loops+extra+1,.upper (widen l) b)
        | (extra,.upper l r) => (loops+extra,.upper (widen l) (widen r ++ b)))
    (fun j => match state with
      | (loops,.lower a) => (loops,.lower (j::a))
      | (loops,.upper a b) => (loops,.upper (j::a) b))
    i

/-- Reduce at the right boundary while retaining the number of circles
created by square reductions. -/
def reduceRight : (n : Nat) → Word (n+1) → Nat × RightForm n
  | 0 => fun w => w.foldr (fun _ state => prependOne state) (0,.lower [])
  | n+1 => fun w => w.foldr (prepend (reduceRight n)) (0,.lower [])

private theorem Reduce.prepend {a b : Word n} {k : Nat} (step : Reduce n a b k) (front : Word n) :
    Reduce n (front ++ a) (front ++ b) k := by
  simpa only [List.append_nil] using step.context front []

private theorem commute_word (i : Fin n) (w : Word n) (apart : ∀ j ∈ w, i.val+1 < j.val ∨ j.val+1 < i.val) :
    Reduce n ([i] ++ w) (w ++ [i]) 0 ∧ Reduce n (w ++ [i]) ([i] ++ w) 0 := by
  induction w with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons j w ih =>
    have inside := apart j List.mem_cons_self
    have ⟨forward,backward⟩ := ih (fun q h => apart q (List.mem_cons_of_mem _ h))
    have step := (Reduce.commute i j inside).context [] w
    have back := (Reduce.commute j i inside.symm).context [] w
    refine ⟨?_,?_⟩
    · simpa only [List.nil_append,List.append_assoc,List.singleton_append,List.cons_append] using
        step.next (forward.prepend [j])
    · simpa only [List.nil_append,List.append_assoc,List.singleton_append,List.cons_append] using
        (backward.prepend [j]).next back

private theorem commute_outer (a : Word n) :
    Reduce (n+2) ([Fin.last (n+1)] ++ widen (widen a)) (widen (widen a) ++ [Fin.last (n+1)]) 0 ∧
    Reduce (n+2) (widen (widen a) ++ [Fin.last (n+1)]) ([Fin.last (n+1)] ++ widen (widen a)) 0 := by
  apply commute_word
  intro j hj
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hk
  have bound := l.isLt
  right
  change l.val+1 < n+1
  omega

private theorem through_lower (a : Word n) (b : Word (n+1)) :
    Reduce (n+2) ([Fin.last (n+1)] ++ widen (widen a) ++ [Fin.last (n+1)] ++ widen b)
      (RightForm.upper (widen a) b).word 1 := by
  let i := Fin.last (n+1)
  have shift : Reduce (n+2) ([i] ++ widen (widen a) ++ [i] ++ widen b)
      (widen (widen a) ++ [i,i] ++ widen b) 0 := by
    simpa only [List.nil_append,List.append_assoc,List.singleton_append,List.cons_append] using
      (commute_outer a).1.context [] ([i] ++ widen b)
  exact shift.next ((Reduce.square i).context (widen (widen a)) (widen b))

private theorem through_upper (a b : Word n) (rest : Word (n+1)) :
    Reduce (n+2) ([Fin.last (n+1)] ++ widen (RightForm.upper a b).word ++ [Fin.last (n+1)] ++ widen rest)
      (RightForm.upper (widen a) (widen b ++ rest)).word 0 := by
  let i := Fin.last (n+1)
  let j := (Fin.last n).castSucc
  let left := widen (widen a)
  let right := widen (widen b)
  let tail := widen rest
  have first : Reduce (n+2) ([i] ++ left ++ [j] ++ right ++ [i] ++ tail)
      (left ++ [i] ++ [j] ++ right ++ [i] ++ tail) 0 := by
    simpa only [List.nil_append,List.append_assoc] using
      (commute_outer a).1.context [] ([j] ++ right ++ [i] ++ tail)
  have second : Reduce (n+2) (left ++ [i] ++ [j] ++ right ++ [i] ++ tail)
      (left ++ [i,j,i] ++ right ++ tail) 0 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append,i,right] using
      (commute_outer b).2.context (left ++ [i,j]) tail
  have last : Reduce (n+2) (left ++ [i,j,i] ++ right ++ tail)
      (left ++ [i] ++ right ++ tail) 0 := by
    simpa only [List.append_assoc] using (Reduce.sandwich i j rfl).context left (right++tail)
  simpa only [RightForm.word,TemperleyLiebZero.widen,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,left,right,tail,i,j] using first.next (second.next last)

private theorem substitute_between {a b : Word (n+1)} {k : Nat} (rest : Word (n+1))
    (step : Reduce (n+1) a b k) :
    Reduce (n+2) ([Fin.last (n+1)] ++ widen a ++ [Fin.last (n+1)] ++ widen rest)
      ([Fin.last (n+1)] ++ widen b ++ [Fin.last (n+1)] ++ widen rest) k := by
  simpa only [List.append_assoc] using step.liftWidth.context [Fin.last (n+1)] ([Fin.last (n+1)] ++ widen rest)

private theorem zero_word (w : Word 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons i _ => exact Fin.elim0 i

/-- The computed right form has a cap-word reduction with the recorded
number of extra circles. -/
theorem reduceRight_correct (n : Nat) (w : Word (n+1)) :
    Reduce (n+1) w (reduceRight n w).2.word (reduceRight n w).1 := by
  induction n with
  | zero =>
    induction w with
    | nil => exact .refl _
    | cons i w ih =>
      have atLast : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      change Reduce 1 (Fin.last 0::w) (prependOne (reduceRight 0 w)).2.word (prependOne (reduceRight 0 w)).1
      rcases h : reduceRight 0 w with ⟨loops,form⟩
      rw [h] at ih
      cases form with
      | lower a =>
        rw [zero_word a] at ih ⊢
        exact ih.prepend [Fin.last 0]
      | upper a b =>
        rw [zero_word a,zero_word b] at ih ⊢
        have added := ih.prepend [Fin.last 0]
        exact added.next (.square (Fin.last 0))
  | succ n ih =>
    induction w with
    | nil => exact .refl _
    | cons i w iw =>
      change Reduce (n+2) (i::w) (prepend (reduceRight n) i (reduceRight (n+1) w)).2.word
        (prepend (reduceRight n) i (reduceRight (n+1) w)).1
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [prepend,Fin.lastCases_last]
        rcases h : reduceRight (n+1) w with ⟨loops,form⟩
        rw [h] at iw
        cases form with
        | lower a => exact iw.prepend [Fin.last (n+1)]
        | upper a b =>
          have start := iw.prepend [Fin.last (n+1)]
          have reduceInner := ih a
          rcases inner : reduceRight n a with ⟨extra,form⟩
          rw [inner] at reduceInner
          have replace := substitute_between b reduceInner
          simp only [inner]
          have progress : Reduce (n+2) (Fin.last (n+1)::w)
              ([Fin.last (n+1)] ++ widen form.word ++ [Fin.last (n+1)] ++ widen b) (loops+extra) := by
            exact start.next (by simpa only [RightForm.word,List.append_assoc] using replace)
          cases form with
          | lower l => exact progress.next (through_lower l b)
          | upper l r => simpa only [Nat.add_zero] using progress.next (through_upper l r b)
      · simp only [prepend,Fin.lastCases_castSucc]
        rcases h : reduceRight (n+1) w with ⟨loops,form⟩
        rw [h] at iw
        cases form <;> exact iw.prepend [j.castSucc]

/-- The number of circles in the closure of a cap word, computed by
successively removing the rightmost strand. -/
def closedCount : (n : Nat) → Word n → Nat
  | 0, _ => 1
  | n+1, w =>
    let (loops,form) := reduceRight n w
    loops + match form with
    | .lower a => closedCount n a+1
    | .upper a b => closedCount n (b++a)

/-- The right reduction computes the complete closure count, including
the internal circles which have already been separated. -/
theorem closedCount_correct (n : Nat) (w : Word n) : closedCount n w = componentCount (capRows w) := by
  induction n with
  | zero =>
    rw [zero_word w]
    decide +kernel
  | succ n ih =>
    have step := (reduceRight_correct n w).count [] []
    simp only [List.nil_append,List.append_nil] at step
    unfold closedCount
    rcases state : reduceRight n w with ⟨loops,form⟩
    rw [state] at step
    cases form with
    | lower a =>
      simp only [RightForm.word,capRows_widen,componentCount_widen] at step
      simpa only [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step.symm
    | upper a b =>
      simp only [RightForm.word,capped_count] at step
      simpa only [ih,Nat.add_comm] using step.symm

/-- Partially close a cap word on its rightmost strand. The returned
word has the original width and acts inside the outer cap sandwich. -/
def outerExpectation : (n : Nat) → Word n → Nat × Word n
  | 0, _ => (1,[])
  | n+1, word =>
    match reduceRight n word with
    | (loops,.lower a) => (loops+1,widen a)
    | (loops,.upper a b) => (loops,widen (a++b))

/-- An outer cap sandwich leaves a single outer cap and the partially
closed inner word, together with the recorded circles. -/
theorem outerExpectation_correct (n : Nat) (w : Word n) :
    Reduce (n+1) ([Fin.last n] ++ widen w ++ [Fin.last n])
      ([Fin.last n] ++ widen (outerExpectation n w).2) (outerExpectation n w).1 := by
  cases n with
  | zero =>
    rw [zero_word w]
    exact .square (Fin.last 0)
  | succ n =>
    have reduced := reduceRight_correct n w
    rcases state : reduceRight n w with ⟨loops,form⟩
    rw [state] at reduced
    have insert := substitute_between [] reduced
    simp only [TemperleyLiebZero.widen,List.map_nil,List.append_nil] at insert
    simp only [outerExpectation,state]
    cases form with
    | lower a =>
      have collapse := through_lower a []
      simp only [RightForm.word,TemperleyLiebZero.widen,List.map_nil,List.append_nil] at collapse
      have move := (commute_outer a).2
      have same : Reduce (n+2) ([Fin.last (n+1)] ++ widen (widen a) ++ [Fin.last (n+1)])
          ([Fin.last (n+1)] ++ widen (widen a)) (1+0) := collapse.next move
      simpa only [RightForm.word,Nat.add_zero,TemperleyLiebZero.widen,List.map_nil,List.append_nil]
        using insert.next same
    | upper a b =>
      have collapse := through_upper a b []
      simp only [List.append_nil,RightForm.word,TemperleyLiebZero.widen,List.map_nil] at collapse
      have move := (commute_outer a).2.context [] (widen (widen b))
      have combined := insert.next (collapse.next move)
      simpa only [RightForm.word,TemperleyLiebZero.widen,List.map_append,List.append_assoc,List.nil_append,Nat.add_zero]
        using combined

theorem closedCount_cycle (a b : Word n) : closedCount n (a++b) = closedCount n (b++a) := by
  simpa only [closedCount_correct,capRows_append] using componentCount_cycle (capRows a) (capRows b)

theorem closedCount_widen (word : Word n) : closedCount (n+1) (widen word) = closedCount n word+1 := by
  rw [closedCount_correct,capRows_widen,componentCount_widen,closedCount_correct]

theorem closedCount_capped (a b : Word n) :
    closedCount (n+1) (widen a ++ [Fin.last n] ++ widen b) = closedCount n (b++a) := by
  simpa only [closedCount_correct] using capped_count a b

private theorem closedCount_capped_left (word : Word n) :
    closedCount (n+1) ([Fin.last n] ++ widen word) = closedCount n word := by
  simpa only [TemperleyLiebZero.widen,List.map_nil,List.nil_append,List.append_nil] using closedCount_capped [] word

private theorem closedCount_reduce {a b : Word n} {extra : Nat} (step : Reduce n a b extra) :
    closedCount n a = closedCount n b+extra := by
  simpa only [closedCount_correct,List.nil_append,List.append_nil] using step.count [] []

private theorem widen_append (a b : Word n) : widen (a++b) = widen a ++ widen b := List.map_append

private theorem closedCount_double_cap (a b : Word n) :
    closedCount (n+1) ([Fin.last n] ++ widen a ++ [Fin.last n] ++ widen b) =
      closedCount n ((outerExpectation n a).2 ++ b) + (outerExpectation n a).1 := by
  have step := (outerExpectation_correct n a).context [] (widen b)
  have reduced := closedCount_reduce step
  simpa only [List.nil_append,List.append_assoc,← widen_append,closedCount_capped_left] using reduced

private theorem closedCount_triple_cap (a b c : Word n) :
    closedCount (n+1) ([Fin.last n] ++ widen a ++ [Fin.last n] ++ widen b ++ [Fin.last n] ++ widen c) =
      closedCount n ((outerExpectation n a).2 ++ (outerExpectation n b).2 ++ c) +
        (outerExpectation n a).1 + (outerExpectation n b).1 := by
  have step := (outerExpectation_correct n b).context ([Fin.last n] ++ widen a) (widen c)
  have reduced := closedCount_reduce step
  have shape :
      closedCount (n+1) ([Fin.last n] ++ widen a ++ [Fin.last n] ++ widen b ++ [Fin.last n] ++ widen c) =
        closedCount (n+1) ([Fin.last n] ++ widen a ++ [Fin.last n] ++ widen ((outerExpectation n b).2 ++ c)) +
          (outerExpectation n b).1 := by
    simpa only [widen_append,List.append_assoc] using reduced
  rw [shape,closedCount_double_cap,List.append_assoc]

/-- The selected caps on the outer gap, with the three inner blocks
listed cyclically after the three marked rows. -/
def outerTripleWord (a b c : Word n) (first second third : Bool) : Word (n+1) :=
  (if first then [Fin.last n] else []) ++ widen a ++
    (if second then [Fin.last n] else []) ++ widen b ++
    (if third then [Fin.last n] else []) ++ widen c

/-- The eight outer smoothings reduced to the narrower closure trace. -/
def outerTripleCount (a b c : Word n) : Bool → Bool → Bool → Nat
  | false,false,false => closedCount n (a++b++c)+1
  | true,false,false | false,true,false | false,false,true => closedCount n (a++b++c)
  | true,true,false =>
    closedCount n ((outerExpectation n a).2 ++ b ++ c) + (outerExpectation n a).1
  | true,false,true =>
    closedCount n ((outerExpectation n (a++b)).2 ++ c) + (outerExpectation n (a++b)).1
  | false,true,true =>
    closedCount n ((outerExpectation n b).2 ++ c ++ a) + (outerExpectation n b).1
  | true,true,true =>
    closedCount n ((outerExpectation n a).2 ++ (outerExpectation n b).2 ++ c) +
      (outerExpectation n a).1 + (outerExpectation n b).1

/-- Exact closure-circle counts for all eight smoothings of three
crossings at one outer generator. -/
theorem outerTripleCount_correct (a b c : Word n) (first second third : Bool) :
    closedCount (n+1) (outerTripleWord a b c first second third) =
      outerTripleCount a b c first second third := by
  cases first <;> cases second <;> cases third <;>
    simp only [outerTripleWord,outerTripleCount,ite_true,ite_false,Bool.false_eq_true,List.nil_append,List.append_nil]
  · rw [← widen_append,← widen_append,closedCount_widen]
  · rw [← widen_append,closedCount_capped,closedCount_cycle c (a++b)]
  · have eq := closedCount_capped a (b++c)
    rw [closedCount_cycle (b++c) a] at eq
    simpa only [List.append_assoc,widen_append] using eq
  · rw [show widen a ++ [Fin.last n] ++ widen b ++ [Fin.last n] ++ widen c =
      widen a ++ ([Fin.last n] ++ widen b ++ [Fin.last n] ++ widen c) by simp only [List.append_assoc],
      closedCount_cycle, List.append_assoc ([Fin.last n] ++ widen b ++ [Fin.last n]) (widen c) (widen a),
      ← widen_append, closedCount_double_cap,List.append_assoc]
  · simpa only [widen_append,List.append_assoc] using closedCount_capped_left (a++b++c)
  · simpa only [widen_append,List.append_assoc] using closedCount_double_cap (a++b) c
  · simpa only [widen_append,List.append_assoc] using closedCount_double_cap a (b++c)
  · exact closedCount_triple_cap a b c

end Jones.TemperleyLiebLoop
