import Init.Data.Array
import Init.Data.List

/-! A finite checker for crossing-removing and crossing-preserving
Reidemeister moves on oriented one-component Gauss diagrams. -/

namespace Jones.GaussReidemeister

structure Event where
  crossing : Nat
  over : Bool
  positive : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

abbrev Code := List Event

def Event.relabel (f : Nat → Nat) (e : Event) : Event := { e with crossing := f e.crossing }

/-- Rename crossings, leaving the order, overpasses, and signs unchanged. -/
def Code.relabel (f : Nat → Nat) (g : Code) : Code := g.map (Event.relabel f)

/-- Each crossing has one overpass and one underpass with the same sign. -/
def wellFormed (g : Code) : Bool := g.all fun e =>
  g.count e == 1 && g.count {e with over := !e.over} == 1 &&
    (g.filter fun f => f.crossing == e.crossing).length == 2

inductive Move where
  | curl (crossing : Nat)
  | bigon (first second : Nat)
  | triangle (top bottom middle : Nat)

def Move.relabel (f : Nat → Nat) : Move → Move
  | .curl c => .curl (f c)
  | .bigon c d => .bigon (f c) (f d)
  | .triangle i j k => .triangle i j k

private def adjacent (g : Code) : List (Event × Event) := g.zip (g.drop 1 ++ g.take 1)

-- Half-edge order clockwise from the incoming overpass.
private def port (e : Event) (outgoing : Bool) : Nat :=
  if e.over then (if outgoing then 2 else 0)
  else if e.positive == outgoing then 1 else 3

/-- Clockwise quarter-turn count between two incident crossing ports. -/
def turn (arrive : Event) (incomingPort : Bool) (depart : Event) (outgoingPort : Bool) : Nat :=
  (4 + port depart outgoingPort - port arrive incomingPort) % 4

theorem turn_forward_switch {enter exit : Event} (sign : enter.positive = exit.positive)
    (passes : enter.over ≠ exit.over) :
    turn enter false exit true = if enter.over == enter.positive then 1 else 3 := by
  obtain ⟨i,u,p⟩ := enter
  obtain ⟨j,v,q⟩ := exit
  change p = q at sign
  subst q
  cases u <;> cases v <;> cases p <;> simp [turn,port] at passes ⊢

private def corner (n : Nat) : Bool := n == 1 || n == 3

private def curlAt (g : Code) (c : Nat) : Bool := (adjacent g).any fun (a,b) =>
  a.crossing == c && b.crossing == c && a.over != b.over

private def bigonAt (g : Code) (c d : Nat) : Bool :=
  let pairs := adjacent g
  c != d && pairs.any fun (a,b) =>
    a.crossing == c && b.crossing == d && a.over && b.over && a.positive != b.positive &&
      pairs.any fun (u,v) =>
        !u.over && !v.over &&
          ((u.crossing == d && v.crossing == c &&
              let x := turn b false u true
              corner x && x == turn v false a true) ||
           (u.crossing == c && v.crossing == d &&
              let x := turn b false v false
              corner x && x == turn u true a true))

private def followedArc (a b : Event) (backwards : Bool) : Event × Event :=
  if backwards then (b,a) else (a,b)

private def join (arrive depart : Event) : Bool :=
  arrive.crossing == depart.crossing && arrive.over != depart.over

private def triangleAt (g : Array Event) (i j k : Nat) : Bool :=
  let n := g.size
  let i' := (i+1)%n
  let j' := (j+1)%n
  let k' := (k+1)%n
  let a := g[i]!
  let b := g[i']!
  let c := g[j]!
  let d := g[j']!
  let e := g[k]!
  let f := g[k']!
  i < n && j < n && k < n && [i,i',j,j',k,k'].eraseDups.length == 6 &&
    a.over && b.over && !c.over && !d.over && e.over != f.over &&
    a.crossing != b.crossing && c.crossing != d.crossing && e.crossing != f.crossing &&
    [false,true].any fun x => [false,true].any fun y => [false,true].any fun z =>
      let (topStart,topEnd) := followedArc a b x
      let (bottomStart,bottomEnd) := followedArc c d y
      let (middleStart,middleEnd) := followedArc e f z
      let t := turn topEnd x bottomStart (!y)
      join topEnd bottomStart && join bottomEnd middleStart && join middleEnd topStart &&
        corner t && t == turn bottomEnd y middleStart (!z) && t == turn middleEnd z topStart (!x)

private def swapNext (g : Array Event) (i : Nat) : Array Event :=
  let j := (i+1)%g.size
  (g.set! i g[j]!).set! j g[i]!

def Move.apply (g : Code) : Move → Option Code
  | .curl c => if curlAt g c then some (g.filter fun e => e.crossing != c) else none
  | .bigon c d => if bigonAt g c d then some (g.filter fun e => e.crossing != c && e.crossing != d) else none
  | .triangle i j k =>
    let a := g.toArray
    if triangleAt a i j k then some (swapNext (swapNext (swapNext a i) j) k).toList else none

theorem curl_adjacent_visits {g h : Code} {label : Nat} (checked : (Move.curl label).apply g = some h) :
    ∃ a b : Event, (a,b) ∈ g.zip (g.drop 1 ++ g.take 1) ∧ a.crossing = label ∧ b.crossing = label := by
  simp only [Move.apply] at checked
  split at checked
  · rename_i curl
    obtain ⟨⟨a,b⟩,member,visits⟩ := List.any_eq_true.mp curl
    simp only [Bool.and_eq_true,beq_iff_eq] at visits
    exact ⟨a,b,member,visits.1.1,visits.1.2⟩
  · contradiction

theorem bigon_over_visits {g h : Code} {c d : Nat} (checked : (Move.bigon c d).apply g = some h) :
    c ≠ d ∧ ∃ a b : Event, (a,b) ∈ g.zip (g.drop 1 ++ g.take 1) ∧
      a.crossing = c ∧ b.crossing = d ∧ a.over = true ∧ b.over = true ∧ a.positive ≠ b.positive := by
  simp only [Move.apply] at checked
  split at checked
  · rename_i bigon
    simp only [bigonAt,Bool.and_eq_true,bne_iff_ne] at bigon
    obtain ⟨⟨a,b⟩,member,visits⟩ := List.any_eq_true.mp bigon.2
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at visits
    exact ⟨bigon.1,a,b,member,visits.1.1.1.1.1,visits.1.1.1.1.2,visits.1.1.1.2,
      visits.1.1.2,visits.1.2⟩
  · contradiction

theorem bigon_under_visits {g h : Code} {c d : Nat} (checked : (Move.bigon c d).apply g = some h) :
    ∃ u v : Event, (u,v) ∈ g.zip (g.drop 1 ++ g.take 1) ∧ u.over = false ∧ v.over = false ∧
      (u.crossing = d ∧ v.crossing = c ∨ u.crossing = c ∧ v.crossing = d) := by
  simp only [Move.apply] at checked
  split at checked
  · rename_i bigon
    simp only [bigonAt,Bool.and_eq_true] at bigon
    obtain ⟨⟨a,b⟩,_,visits⟩ := List.any_eq_true.mp bigon.2
    simp only [Bool.and_eq_true] at visits
    obtain ⟨⟨u,v⟩,member,under⟩ := List.any_eq_true.mp visits.2
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at under
    exact ⟨u,v,member,under.1.1,under.1.2,under.2.elim
      (fun reversed => .inl reversed.1) (fun forward => .inr forward.1)⟩
  · contradiction

private theorem label_beq (f : Nat → Nat) (inj : Function.Injective f) (a b : Nat) :
    (f a == f b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun eq => inj eq,congrArg f⟩

private theorem adjacent_relabel (f : Nat → Nat) (g : Code) :
    adjacent (g.relabel f) = (adjacent g).map (fun (a,b) => (a.relabel f,b.relabel f)) := by
  simp only [adjacent,Code.relabel,← List.map_drop,← List.map_take,← List.map_append,List.zip_map]
  rfl

private theorem curlAt_relabel (f : Nat → Nat) (inj : Function.Injective f) (g : Code) (c : Nat) :
    curlAt (g.relabel f) (f c) = curlAt g c := by
  simp [curlAt,adjacent_relabel,List.any_map,Function.comp_def,Event.relabel,label_beq f inj]

private theorem bigonAt_relabel (f : Nat → Nat) (inj : Function.Injective f)
    (g : Code) (c d : Nat) : bigonAt (g.relabel f) (f c) (f d) = bigonAt g c d := by
  simp [bigonAt,adjacent_relabel,List.any_map,Function.comp_def,turn,port,Event.relabel,bne,label_beq f inj]

private theorem followedArc_relabel (f : Nat → Nat) (a b : Event) (backwards : Bool) :
    followedArc (a.relabel f) (b.relabel f) backwards =
      ((followedArc a b backwards).1.relabel f,(followedArc a b backwards).2.relabel f) := by
  cases backwards <;> rfl

private theorem get_map_relabel (f : Nat → Nat) (g : Array Event) (i : Nat) (hi : i < g.size) :
    (g.map (Event.relabel f))[i]! = g[i]!.relabel f := by
  rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_map,getElem!_pos g i hi]

private theorem triangleAt_relabel (f : Nat → Nat) (inj : Function.Injective f)
    (g : Array Event) (i j k : Nat) : triangleAt (g.map (Event.relabel f)) i j k = triangleAt g i j k := by
  by_cases hi : i < g.size
  · by_cases hj : j < g.size
    · by_cases hk : k < g.size
      · have positive : 0 < g.size := by omega
        simp only [triangleAt,Array.size_map,get_map_relabel f g i hi,get_map_relabel f g j hj,
          get_map_relabel f g k hk,get_map_relabel f g _ (Nat.mod_lt (i+1) positive),
          get_map_relabel f g _ (Nat.mod_lt (j+1) positive),get_map_relabel f g _ (Nat.mod_lt (k+1) positive),
          followedArc_relabel]
        simp only [join,turn,port,Event.relabel,bne,label_beq f inj] <;> rfl
      · simp [triangleAt,hk]
    · simp [triangleAt,hj]
  · simp [triangleAt,hi]

private theorem swapNext_size (g : Array Event) (i : Nat) : (swapNext g i).size = g.size := by
  simp [swapNext]

private theorem swapNext_relabel (f : Nat → Nat) (g : Array Event) (i : Nat) (hi : i < g.size) :
    swapNext (g.map (Event.relabel f)) i = (swapNext g i).map (Event.relabel f) := by
  have positive : 0 < g.size := by omega
  simp only [swapNext,Array.size_map,get_map_relabel f g i hi,
    get_map_relabel f g _ (Nat.mod_lt (i+1) positive),Array.set!_eq_setIfInBounds,Array.map_setIfInBounds]

/-- The local checker commutes with injective renaming of crossing labels. -/
theorem Move.apply_relabel (f : Nat → Nat) (inj : Function.Injective f) (g : Code) (m : Move) :
    (m.relabel f).apply (g.relabel f) = (m.apply g).map (Code.relabel f) := by
  cases m with
  | curl c =>
    simp only [Move.relabel,Move.apply,curlAt_relabel f inj]
    split <;> simp [Code.relabel,List.filter_map,Function.comp_def,Event.relabel,bne,label_beq f inj]
  | bigon c d =>
    simp only [Move.relabel,Move.apply,bigonAt_relabel f inj]
    split <;> simp [Code.relabel,List.filter_map,Function.comp_def,Event.relabel,bne,label_beq f inj]
  | triangle i j k =>
    simp only [Move.relabel,Move.apply,Code.relabel,← List.map_toArray,triangleAt_relabel f inj]
    split
    · rename_i checked
      have bounds : i < g.toArray.size ∧ j < g.toArray.size ∧ k < g.toArray.size := by
        simp only [triangleAt,Bool.and_eq_true,decide_eq_true_eq] at checked
        grind
      rw [swapNext_relabel f _ _ bounds.1,swapNext_relabel f _ _ (by simpa [swapNext_size] using bounds.2.1),
        swapNext_relabel f _ _ (by simpa [swapNext_size] using bounds.2.2)]
      simp [Code.relabel]
    · rfl

def replay : Code → List Move → Option Code
  | g, [] => some g
  | g, m :: ms => (m.apply g).bind fun h => replay h ms

/-- Reachability by the three local checks, with each intermediate Gauss code recorded
by the relation. -/
inductive Reduces : Code → Code → Prop where
  | refl (g : Code) : Reduces g g
  | step {g h k : Code} (m : Move) : m.apply g = some h → Reduces h k → Reduces g k

theorem replay_sound {g h : Code} (moves : List Move) (checked : replay g moves = some h) : Reduces g h := by
  induction moves generalizing g with
  | nil => cases checked; exact .refl _
  | cons m moves ih =>
    cases step : m.apply g with
    | none => simp [replay, step] at checked
    | some k => exact .step m step (ih (by simpa [replay, step] using checked))

/-- Restrict a code to crossing labels below `bound`. -/
def below (g : Code) (bound : Nat) : Code := g.filter fun e => e.crossing < bound

/-- Test a consecutive pair in the code obtained after deleting higher labels. -/
def nestedBigonAt (g : Code) (first : Nat) : Bool := bigonAt (below g (first+2)) first (first+1)

private theorem nestedBigonAt_step (g : Code) (first : Nat) (checked : nestedBigonAt g first = true) :
    (Move.bigon first (first+1)).apply (below g (first+2)) = some (below g first) := by
  simp only [Move.apply, nestedBigonAt] at checked ⊢
  simp only [checked, ↓reduceIte]
  rw [below, below, List.filter_filter]
  congr 1
  apply congrArg (fun p : Event → Bool => g.filter p)
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  omega

/-- Verify the deletion of consecutively numbered inverse pairs using each
pair's restriction of the original code. -/
theorem nestedBigons_sound (g : Code) (first count : Nat)
    (checked : ∀ i < count, nestedBigonAt g (first+2*i) = true) :
    Reduces (below g (first+2*count)) (below g first) := by
  induction count with
  | zero => simpa using Reduces.refl (below g first)
  | succ count ih =>
    have last := nestedBigonAt_step g (first+2*count) (checked _ (Nat.lt_succ_self _))
    rw [show first+2*count+2 = first+2*(count+1) by omega] at last
    exact .step _ last (ih fun i hi => checked i (Nat.lt_succ_of_lt hi))

end Jones.GaussReidemeister
