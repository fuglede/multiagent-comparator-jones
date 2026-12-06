import Init.Data.Array
import Init.Data.List

/-! A finite checker for crossing-removing and crossing-preserving
Reidemeister moves on oriented one-component Gauss diagrams. -/

namespace Jones.GaussReidemeister

structure Event where
  crossing : Nat
  over : Bool
  positive : Bool
  deriving BEq, DecidableEq, Inhabited

abbrev Code := List Event

/-- Each crossing has one overpass and one underpass with the same sign. -/
def wellFormed (g : Code) : Bool := g.all fun e =>
  g.count e == 1 && g.count {e with over := !e.over} == 1 &&
    (g.filter fun f => f.crossing == e.crossing).length == 2

inductive Move where
  | curl (crossing : Nat)
  | bigon (first second : Nat)
  | triangle (top bottom middle : Nat)

private def adjacent (g : Code) : List (Event × Event) := g.zip (g.drop 1 ++ g.take 1)

-- Half-edge order clockwise from the incoming overpass.
private def port (e : Event) (outgoing : Bool) : Nat :=
  if e.over then (if outgoing then 2 else 0)
  else if e.positive == outgoing then 1 else 3

private def turn (arrive : Event) (incomingPort : Bool) (depart : Event) (outgoingPort : Bool) : Nat :=
  (4 + port depart outgoingPort - port arrive incomingPort) % 4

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
