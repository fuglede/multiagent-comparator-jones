import Proofs.CoxeterClosureComponents
import Proofs.DistantResolution
import Proofs.SmoothingBlockCheck
import Proofs.SmoothingBlockEmbedding
import Proofs.SmoothingIdentityDiagram

/-! Circles in two descending passes through the gaps. A doubly capped
outer pair can be removed using the local three-row cap reduction. -/

namespace Jones.DoubledPassCircles

open StabilizationSmoothing (widenRow componentCount_stabilize_capCup)
open SmoothingBlockReduction

/-- The selected routing at a single gap. -/
def routing (cap : Bool) : Routing := if cap then .capCup else .vertical

def outer (n : Nat) (cap : Bool) : Fin (n+1) × Routing := (Fin.last n,routing cap)

/-- The flags start with the widest gap and descend. -/
def rows (select : Bool × Bool → Bool) : (flags : List (Bool × Bool)) → Rows flags.length
  | [] => []
  | z::zs => outer zs.length (select z) :: (rows select zs).map widenRow

private abbrev count (rows : Rows n) : Nat := componentCount rows

private theorem cycle (u v : Rows n) : count (u ++ v) = count (v ++ u) :=
  componentCount_cycle u v

private theorem vertical (front back : Rows n) (i : Fin n) :
    count (front ++ (i,.vertical) :: back) = count (front ++ back) := by
  calc
    _ = count ((i,.vertical) :: (back ++ front)) := by simpa only [List.cons_append] using cycle front ((i,.vertical)::back)
    _ = count (back ++ front) := componentCount_vertical_cons i _
    _ = _ := cycle back front

private theorem vertical_head (i : Fin n) (tail : Rows n) :
    count ((i,.vertical)::tail) = count tail := componentCount_vertical_cons i tail

private theorem single_cap (tail : Rows n) :
    count ((Fin.last n,.capCup) :: tail.map widenRow) = count tail := by
  rw [← List.singleton_append,cycle]
  exact componentCount_stabilize_capCup tail

theorem cons_cases (u v : Rows n) (a b : Bool) (atMostOne : a = false ∨ b = false) :
    count ((outer n a :: u.map widenRow) ++ (outer n b :: v.map widenRow)) =
      count (u ++ v) + (if a || b then 0 else 1) := by
  cases a <;> cases b
  · change count ((Fin.last n,.vertical) :: (u.map widenRow ++ (Fin.last n,.vertical) :: v.map widenRow)) = _
    rw [vertical_head,vertical,← List.map_append]
    exact componentCount_widen _
  · change count ((Fin.last n,.vertical) :: (u.map widenRow ++ (Fin.last n,.capCup) :: v.map widenRow)) = _
    rw [vertical_head,cycle (u.map widenRow),List.cons_append,← List.map_append,single_cap,cycle v u]
    simp
  · change count ((Fin.last n,.capCup) :: (u.map widenRow ++ (Fin.last n,.vertical) :: v.map widenRow)) = _
    have skip := vertical ((Fin.last n,.capCup)::u.map widenRow) (v.map widenRow) (Fin.last n)
    simp only [List.cons_append] at skip
    rw [skip,← List.map_append,single_cap]
    simp
  · simp at atMostOne

private def lastEmbedding (n k : Nat) (rs : Rows k) : Embedding k (n+k) rs where
  column c := n+c
  gap i := ⟨n+i.val,by have := i.isLt; omega⟩
  valid := by intro c hc; omega
  injective := by intro a ha b hb same; omega
  adjacent := by intro r hr; constructor <;> dsimp <;> omega

private theorem double_head (n : Nat) (tail : Rows (n+1)) :
    count ((Fin.last n,.capCup) :: (Fin.last n,.capCup) :: tail) =
      count ((Fin.last n,.capCup) :: tail) + 1 := by
  let rs : Rows 1 := [(0,.capCup),(0,.capCup)]
  let single : Rows 1 := [(0,.capCup)]
  let diagram := rowEdges 0 (0 : Fin 1) .capCup
  have two := ((lastEmbedding n 1 rs).reduction (reductionOfCheck rs diagram 1 (by decide +kernel))).componentCount_eq tail
  have one := ((lastEmbedding n 1 single).reduction (reductionOfCheck single diagram 0 (by decide +kernel))).componentCount_eq tail
  change count ((Fin.last n,.capCup) :: (Fin.last n,.capCup) :: tail) =
    diagramCount (embedDiagram 1 (n+1) (fun c => n+c) diagram) tail + 1 at two
  change count ((Fin.last n,.capCup) :: tail) =
    diagramCount (embedDiagram 1 (n+1) (fun c => n+c) diagram) tail + 0 at one
  rw [one,two]

private theorem triple_head (n : Nat) (tail : Rows (n+2)) :
    count ((Fin.last (n+1),.capCup) :: ((Fin.last n).castSucc,.capCup) :: (Fin.last (n+1),.capCup) :: tail) =
      count ((Fin.last (n+1),.capCup) :: tail) := by
  let rs : Rows 2 := [(1,.capCup),(0,.capCup),(1,.capCup)]
  let single : Rows 2 := [(1,.capCup)]
  let diagram := rowEdges 0 (1 : Fin 2) .capCup
  have three := ((lastEmbedding n 2 rs).reduction (reductionOfCheck rs diagram 0 (by decide +kernel))).componentCount_eq tail
  have one := ((lastEmbedding n 2 single).reduction (reductionOfCheck single diagram 0 (by decide +kernel))).componentCount_eq tail
  change count ((Fin.last (n+1),.capCup) :: ((Fin.last n).castSucc,.capCup) :: (Fin.last (n+1),.capCup) :: tail) =
    diagramCount (embedDiagram 2 (n+2) (fun c => n+c) diagram) tail + 0 at three
  change count ((Fin.last (n+1),.capCup) :: tail) =
    diagramCount (embedDiagram 2 (n+2) (fun c => n+c) diagram) tail + 0 at one
  exact three.trans one.symm

private theorem commute_outer (u : Rows n) (front back : Rows (n+2)) :
    count (front ++ (u.map widenRow).map widenRow ++ (Fin.last (n+1),.capCup) :: back) =
      count (front ++ (Fin.last (n+1),.capCup) :: ((u.map widenRow).map widenRow ++ back)) := by
  induction u generalizing front with
  | nil => simp
  | cons a u ih =>
    let x := widenRow (widenRow a)
    let rest := (u.map widenRow).map widenRow
    let cap : Fin (n+2) × Routing := (Fin.last (n+1),.capCup)
    have moved := ih (front ++ [x])
    have commute := DistantResolution.componentCount_commute front (rest ++ back) x cap (by
      left
      have := a.1.isLt
      change a.1.val+1 < n+1
      omega)
    calc
      _ = count ((front ++ [x]) ++ cap :: (rest ++ back)) := by
        simpa [x,cap,rest,List.append_assoc,List.cons_append] using moved
      _ = _ := by simpa [count,x,cap,rest,List.append_assoc] using commute

theorem double_pass_left_clear (u v : Rows n) (b : Bool) :
    count ((outer (n+1) true :: (outer n false :: u.map widenRow).map widenRow) ++
      (outer (n+1) true :: (outer n b :: v.map widenRow).map widenRow)) =
      count ((outer n false :: u.map widenRow) ++ (outer n b :: v.map widenRow)) + 1 := by
  let r : Fin (n+2) × Routing := (Fin.last (n+1),.capCup)
  let U := (u.map widenRow).map widenRow
  let V := (v.map widenRow).map widenRow
  let a := widenRow (outer n false)
  let d := widenRow (outer n b)
  change count (r :: a :: (U ++ r :: d :: V)) = _
  have skip : count (r :: a :: (U ++ r :: d :: V)) = count (r :: (U ++ r :: d :: V)) :=
    vertical [r] _ (Fin.last n).castSucc
  have restore : count (u.map widenRow ++ outer n b :: v.map widenRow) =
      count ((outer n false :: u.map widenRow) ++ (outer n b :: v.map widenRow)) := (vertical_head _ _).symm
  calc
    _ = count (r :: (U ++ r :: d :: V)) := skip
    _ = count (r :: r :: (U ++ d :: V)) := by
      simpa only [List.cons_append,List.nil_append] using (commute_outer u [r] (d::V))
    _ = count (r :: (U ++ d :: V)) + 1 := double_head _ _
    _ = _ := by
      have grouped : (u.map widenRow ++ outer n b :: v.map widenRow).map widenRow = U ++ d :: V := by
        simp [U,V,d]
      rw [← grouped,single_cap,restore]

theorem double_pass_right_clear (u v : Rows n) :
    count ((outer (n+1) true :: (outer n true :: u.map widenRow).map widenRow) ++
      (outer (n+1) true :: (outer n false :: v.map widenRow).map widenRow)) =
      count ((outer n true :: u.map widenRow) ++ (outer n false :: v.map widenRow)) + 1 := by
  rw [cycle, double_pass_left_clear, cycle (outer n false :: v.map widenRow)]

theorem double_pass_both_caps (u v : Rows n) :
    count ((outer (n+1) true :: (outer n true :: u.map widenRow).map widenRow) ++
      (outer (n+1) true :: (outer n true :: v.map widenRow).map widenRow)) = count (u ++ v) := by
  let r : Fin (n+2) × Routing := (Fin.last (n+1),.capCup)
  let a : Fin (n+2) × Routing := ((Fin.last n).castSucc,.capCup)
  let U := (u.map widenRow).map widenRow
  let V := (v.map widenRow).map widenRow
  change count (r :: a :: (U ++ r :: a :: V)) = _
  calc
    _ = count (r :: a :: r :: (U ++ a :: V)) := by
      simpa only [List.cons_append,List.nil_append] using commute_outer u [r,a] (a::V)
    _ = count (r :: (U ++ a :: V)) := triple_head _ _
    _ = count (u.map widenRow ++ (Fin.last n,.capCup) :: v.map widenRow) := by
      have grouped : (u.map widenRow ++ (Fin.last n,.capCup) :: v.map widenRow).map widenRow = U ++ a :: V := by
        simp [U,V,a,widenRow]
      rw [← grouped,single_cap]
    _ = _ := by rw [cycle (u.map widenRow),List.cons_append,← List.map_append,single_cap,cycle v u]

/-- Count components by examining at most the two widest gaps.
A gap selected twice consumes the next gap when that gap is also selected twice. -/
def circles : List (Bool × Bool) → Nat
  | [] => 1
  | (false,false)::tail => circles tail + 1
  | (false,true)::tail | (true,false)::tail => circles tail
  | [(true,true)] => 2
  | (true,true)::(true,true)::tail => circles tail
  | (true,true)::next::tail => circles (next::tail) + 1

/-- The recurrence computes the defining component count of every
smoothing of two descending passes, at arbitrary width. -/
theorem circles_eq (flags : List (Bool × Bool)) :
    componentCount (rows Prod.fst flags ++ rows Prod.snd flags) = circles flags := by
  change count (rows Prod.fst flags ++ rows Prod.snd flags) = _
  cases flags with
  | nil => rfl
  | cons p tail =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b
    · simp only [rows,cons_cases _ _ false false (.inl rfl),circles_eq tail]
      rfl
    · simp only [rows,cons_cases _ _ false true (.inl rfl),circles_eq tail]
      rfl
    · simp only [rows,cons_cases _ _ true false (.inr rfl),circles_eq tail]
      rfl
    · cases tail with
      | nil => decide +kernel
      | cons q tail =>
        rcases q with ⟨a,b⟩
        cases a <;> cases b
        · have rest := circles_eq ((false,false)::tail)
          simp only [rows] at rest
          simp only [rows,List.length_cons,double_pass_left_clear,rest]
          rfl
        · have rest := circles_eq ((false,true)::tail)
          simp only [rows] at rest
          simp only [rows,List.length_cons,double_pass_left_clear,rest]
          rfl
        · have rest := circles_eq ((true,false)::tail)
          simp only [rows] at rest
          simp only [rows,List.length_cons,double_pass_right_clear,rest]
          rfl
        · simp only [rows,List.length_cons,double_pass_both_caps,circles_eq tail]
          rfl
termination_by flags.length

decreasing_by all_goals (simp_wf <;> omega)

end Jones.DoubledPassCircles
