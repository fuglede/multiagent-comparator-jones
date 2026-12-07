import Proofs.GaussReidemeisterReduction
import Proofs.ClosureOrbitTest

/-! Read the Gauss diagram of a one-component braid closure. -/

namespace Jones.GaussReidemeister

open ClosurePermutation

/-- Move the chosen event to the beginning of a cyclic Gauss code. -/
def startAt (event : Event) (g : Code) : Code :=
  let before := g.takeWhile (· != event)
  g.drop before.length ++ before

private structure StrandTrace where
  origins : Array Nat
  visits : Array Code

private def crossingVisit (entry : Crossing n × Nat) (right : Bool) : Event :=
  let positive := entry.1.sign == .positive
  ⟨entry.2,if right then positive else !positive,positive⟩

/-- The two visits contributed by a labeled crossing, in left-to-right order. -/
def crossingVisits (entry : Crossing n × Nat) : Code :=
  [crossingVisit entry false,crossingVisit entry true]

/-- A crossing meets the two columns at the ends of its gap. -/
def touchesColumn (crossing : Crossing n) (column : Nat) : Prop :=
  column = crossing.index.val ∨ column = crossing.index.val+1

/-- The visit of a strand entering a row at the given column. -/
def visitAt (entry : Crossing n × Nat) (column : Nat) : Code :=
  if column = entry.1.index.val then [crossingVisit entry false]
  else if column = entry.1.index.val+1 then [crossingVisit entry true]
  else []

theorem visitAt_eq_nil_iff (entry : Crossing n × Nat) (column : Nat) :
    visitAt entry column = [] ↔ ¬ touchesColumn entry.1 column := by
  by_cases left : column = entry.1.index.val <;> by_cases right : column = entry.1.index.val+1 <;>
    simp [visitAt,touchesColumn,left,right]

theorem visitAt_label (entry : Crossing n × Nat) (column : Nat) {event : Event}
    (member : event ∈ visitAt entry column) : event.crossing = entry.2 := by
  unfold visitAt at member
  split at member
  · cases List.mem_singleton.mp member; rfl
  · split at member
    · cases List.mem_singleton.mp member; rfl
    · contradiction

theorem visitAt_eq_singleton (entry : Crossing n × Nat) (column : Nat) {event : Event}
    (member : event ∈ visitAt entry column) : visitAt entry column = [event] := by
  unfold visitAt at member ⊢
  split
  · rename_i left
    rw [ite_eq_left left] at member
    rw [List.mem_singleton.mp member]
  · rename_i left
    rw [ite_eq_right left] at member
    split
    · rename_i right
      rw [ite_eq_left right] at member
      rw [List.mem_singleton.mp member]
    · rename_i right
      simp [right] at member

theorem visitAt_positive_eq {entry : Crossing n × Nat} {column : Nat} {event : Event}
    (visit : visitAt entry column = [event]) : event.positive = (entry.1.sign == .positive) := by
  unfold visitAt at visit
  split at visit
  · exact (congrArg Event.positive (List.singleton_inj.mp visit)).symm
  · split at visit
    · exact (congrArg Event.positive (List.singleton_inj.mp visit)).symm
    · contradiction

theorem visitAt_over_eq {entry : Crossing n × Nat} {column : Nat} {event : Event}
    (visit : visitAt entry column = [event]) :
    event.over = if column = entry.1.index.val then !(entry.1.sign == .positive)
      else (entry.1.sign == .positive) := by
  unfold visitAt at visit
  split at visit
  · rename_i left
    have project := congrArg Event.over (List.singleton_inj.mp visit)
    simpa [crossingVisit,left] using project.symm
  · rename_i left
    split at visit
    · have project := congrArg Event.over (List.singleton_inj.mp visit)
      simpa [crossingVisit,left] using project.symm
    · contradiction

theorem over_visit_column {entry : Crossing n × Nat} {column : Nat} {event : Event}
    (visit : visitAt entry column = [event]) (over : event.over = true) :
    column = if entry.1.sign = .positive then entry.1.index.val+1 else entry.1.index.val := by
  unfold visitAt at visit
  split at visit
  · rename_i left
    have property := (congrArg Event.over (List.singleton_inj.mp visit)).trans over
    cases sign : entry.1.sign <;> simp [crossingVisit,sign] at property ⊢
    exact left
  · split at visit
    · rename_i right
      have property := (congrArg Event.over (List.singleton_inj.mp visit)).trans over
      cases sign : entry.1.sign <;> simp [crossingVisit,sign] at property ⊢
      exact right
    · contradiction

/-- Read one strand from its initial column, updating the column at each row. -/
def strandVisits : List (Crossing n × Nat) → Nat → Code
  | [],_ => []
  | entry::rest,column =>
    visitAt entry column ++ strandVisits rest (swap entry.1.index.val column)

private def StrandTrace.cross (trace : StrandTrace) (entry : Crossing n × Nat) : StrandTrace :=
  let i := entry.1.index.val
  let left := trace.origins[i]!
  let right := trace.origins[i+1]!
  let visits := (trace.visits.set! left (crossingVisit entry false :: trace.visits[left]!)).set!
    right (crossingVisit entry true :: trace.visits[right]!)
  ⟨(trace.origins.set! i right).set! (i+1) left,visits⟩

private def StrandTrace.start (width : Nat) : StrandTrace :=
  ⟨(List.range width).toArray,Array.replicate width []⟩

private theorem start_origins_at (width i : Nat) (inside : i < width) :
    (StrandTrace.start width).origins[i]! = i := by
  change ((List.range width).toArray)[i]! = i
  rw [getElem!_pos ((List.range width).toArray) i (by simpa),List.getElem_toArray,List.getElem_range]

private def inverseOrigins (origins : Array Nat) (width : Nat) : Array Nat :=
  (List.range width).foldl (fun result j => result.set! origins[j]! j) (Array.replicate width 0)

/-- Record the two crossing visits along each strand and then concatenate
them in closure order. Requires distinct crossing labels and a single circuit. -/
def braidCode (b : Braid) (labels : List Nat) : Option Code :=
  let width := b.gaps+1
  if b.word.length = labels.length ∧ labels.Nodup then
    let trace := (b.word.zip labels).foldl StrandTrace.cross (StrandTrace.start width)
    let destinations := inverseOrigins trace.origins width
    let next (i : Nat) := destinations[i]!
    let circuit := orbitPrefix next 0 width
    if circuit.Nodup ∧ iterateFrom next 0 width = 0 then
      some (circuit.flatMap fun i => trace.visits[i]!.reverse)
    else none
  else none

private theorem cross_origins_size (trace : StrandTrace) (entry : Crossing n × Nat) :
    (trace.cross entry).origins.size = trace.origins.size := by
  simp [StrandTrace.cross]

private theorem cross_origins_at (trace : StrandTrace) (entry : Crossing n × Nat)
    (width : trace.origins.size = n+1) (j : Nat) :
    (trace.cross entry).origins[j]! = trace.origins[swap entry.1.index.val j]! := by
  let i := entry.1.index.val
  have hi : i < trace.origins.size := by rw [width]; have := entry.1.index.isLt; omega
  have hi' : i+1 < trace.origins.size := by rw [width]; have := entry.1.index.isLt; omega
  have apart : i ≠ i+1 := by omega
  change (((trace.origins.set! i trace.origins[i+1]!).set! (i+1) trace.origins[i]!)[j]!) = _
  by_cases left : j = i
  · subst j
    rw [Array.getElem!_set!_ne _ _ _ _ apart.symm,Array.getElem!_set!_self _ _ _ hi]
    simp [swap,i]
  by_cases right : j = i+1
  · subst j
    rw [Array.getElem!_set!_self _ _ _ (by simpa using hi')]
    simp [swap,i]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm right),Array.getElem!_set!_ne _ _ _ _ (Ne.symm left)]
    change trace.origins[j]! = trace.origins[swap i j]!
    simp [swap,left,right]

private theorem fold_origins_at (entries : List (Crossing n × Nat)) (trace : StrandTrace)
    (width : trace.origins.size = n+1) (j : Nat) :
    (entries.foldl StrandTrace.cross trace).origins[j]! =
      trace.origins[follow (entries.map (fun entry => entry.1.index)).reverse j]! := by
  induction entries generalizing trace j with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.foldl_cons,ih _ (by simpa [cross_origins_size] using width),cross_origins_at _ _ width]
    simp [follow,List.map_cons,List.reverse_cons,List.foldl_append]

private theorem inverseOrigins_at (origins : Array Nat) (width x j : Nat) (hx : x < width) (hj : j < width)
    (unique : ∀ k < width, origins[k]! = x ↔ k = j) : (inverseOrigins origins width)[x]! = j := by
  let write (result : Array Nat) (k : Nat) := result.set! origins[k]! k
  have read (result : Array Nat) (size : result.size = width) {k : Nat} (hk : k < width) :
      (write result k)[x]! = if k = j then j else result[x]! := by
    simp only [write]
    by_cases same : k = j
    · subst k
      have atX := (unique j hj).mpr rfl
      rw [atX,Array.getElem!_set!_self _ _ _ (size ▸ hx),ite_eq_left rfl]
    · have off := fun eq => same ((unique k hk).mp eq)
      rw [Array.getElem!_set!_ne _ _ _ _ off,ite_eq_right same]
  have foldRead (cols : List Nat) (result : Array Nat) (size : result.size = width)
      (valid : ∀ k ∈ cols, k < width) :
      (cols.foldl write result)[x]! = if j ∈ cols then j else result[x]! := by
    induction cols generalizing result with
    | nil => simp
    | cons k rest ih =>
      rw [List.foldl_cons,ih _ (by simpa [write] using size) (fun v mem => valid v (List.mem_cons_of_mem _ mem)),
        read result size (valid k List.mem_cons_self)]
      by_cases same : k = j <;> by_cases included : j ∈ rest <;> simp [same,Ne.symm,included]
  exact (foldRead (List.range width) (Array.replicate width 0) (by simp)
    (fun _ => List.mem_range.mp)).trans (ite_eq_left (List.mem_range.mpr hj))

private theorem traceDestinations_at (b : Braid) (labels : List Nat) (complete : b.word.length = labels.length)
    (x : Nat) (hx : x < b.gaps+1) :
    let width := b.gaps+1
    let trace := (b.word.zip labels).foldl StrandTrace.cross (StrandTrace.start width)
    (inverseOrigins trace.origins width)[x]! = follow (b.word.map Crossing.index) x := by
  let indices := b.word.map Crossing.index
  have unzip : (b.word.zip labels).map (fun entry => entry.1.index) = indices := by
    change (b.word.zip labels).map (Crossing.index ∘ Prod.fst) = indices
    rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq complete)]
  apply inverseOrigins_at _ _ x (follow indices x) hx (follow_valid _ _ hx)
  intro k hk
  rw [fold_origins_at _ _ (by simp [StrandTrace.start]),unzip]
  rw [start_origins_at _ _ (follow_valid indices.reverse k hk)]
  constructor
  · intro eq
    have undo := follow_reverse indices.reverse k
    rw [List.reverse_reverse] at undo
    exact undo.symm.trans (congrArg (follow indices) eq)
  · intro eq
    rw [eq,follow_reverse]

private theorem visits_agree (indices : List (Fin n)) (next : Nat → Nat)
    (agrees : ∀ j < n+1, next j = follow indices j) {start : Nat} (valid : start < n+1) (fuel : Nat) :
    orbitPrefix next start fuel = orbitPrefix (follow indices) start fuel ∧
      iterateFrom next start fuel = iterateFrom (follow indices) start fuel := by
  induction fuel generalizing start with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    have tail := ih (follow_valid indices start valid)
    simp only [orbitPrefix,iterateFrom,agrees start valid,tail.1,tail.2,and_self]

/-- For a complete set of distinct crossing labels, the Gauss-code
reader succeeds exactly on the knot braids of the challenge. -/
theorem braidCode_isSome_iff (b : Braid) (labels : List Nat) :
    (braidCode b labels).isSome = true ↔
      b.word.length = labels.length ∧ labels.Nodup ∧ IsKnot b := by
  by_cases labelCheck : b.word.length = labels.length ∧ labels.Nodup
  · let trace := (b.word.zip labels).foldl StrandTrace.cross (StrandTrace.start (b.gaps+1))
    let next (i : Nat) := (inverseOrigins trace.origins (b.gaps+1))[i]!
    have route := visits_agree (b.word.map Crossing.index) next
      (traceDestinations_at b labels labelCheck.1) (start := 0) (by omega) (b.gaps+1)
    rw [braidCode,ite_eq_left labelCheck]
    change (if (orbitPrefix next 0 (b.gaps+1)).Nodup ∧ iterateFrom next 0 (b.gaps+1) = 0 then
      some _ else none).isSome = true ↔ _
    rw [route.1,route.2]
    have criterion := fullOrbit_iff_cycleCount_one (b.word.map Crossing.index)
    rw [← componentCount_eq_cycleCount, ← IsKnot] at criterion
    split <;> simp_all
  · simp [braidCode,labelCheck,← and_assoc]

theorem braidCode_isKnot {b : Braid} {labels : List Nat} {code : Code}
    (found : braidCode b labels = some code) : IsKnot b :=
  ((braidCode_isSome_iff b labels).mp (by simp [found])).2.2

private def StrandTrace.relabel (f : Nat → Nat) (trace : StrandTrace) : StrandTrace :=
  ⟨trace.origins,trace.visits.map (Code.relabel f)⟩

private theorem relabel_visit_at (f : Nat → Nat) (visits : Array Code) (i : Nat) :
    (visits.map (Code.relabel f))[i]! = (visits[i]!).relabel f := by
  by_cases present : i < visits.size
  · rw [getElem!_pos _ _ (by simpa using present),Array.getElem_map,getElem!_pos visits i present]
  · rw [getElem!_neg visits i present,getElem!_neg _ _ (by simpa using present)]
    rfl

private theorem cross_relabel (f : Nat → Nat) (trace : StrandTrace) (entry : Crossing n × Nat) :
    (trace.relabel f).cross (entry.1,f entry.2) = (trace.cross entry).relabel f := by
  obtain ⟨c,label⟩ := entry
  simp only [StrandTrace.cross,StrandTrace.relabel,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds,
    Code.relabel,List.map_cons,Event.relabel,crossingVisit]
  have read (i : Nat) := relabel_visit_at f trace.visits i
  simp only [Code.relabel] at read
  rw [read,read]

private theorem fold_relabel (f : Nat → Nat) (entries : List (Crossing n × Nat)) (trace : StrandTrace) :
    (entries.map (fun entry => (entry.1,f entry.2))).foldl StrandTrace.cross (trace.relabel f) =
      (entries.foldl StrandTrace.cross trace).relabel f := by
  induction entries generalizing trace with
  | nil => rfl
  | cons entry rest ih => rw [List.map_cons,List.foldl_cons,cross_relabel,ih,List.foldl_cons]

/-- Renaming valid crossing labels commutes with the Gauss-code reader. -/
theorem braidCode_relabel (b : Braid) (labels : List Nat) (f : Nat → Nat) (inj : Function.Injective f) :
    braidCode b (labels.map f) = (braidCode b labels).map (Code.relabel f) := by
  have nodup : (labels.map f).Nodup ↔ labels.Nodup := by
    simp only [List.Nodup,List.pairwise_map]
    exact ⟨fun h => h.imp (fun ne eq => ne (congrArg f eq)),fun h => h.imp (fun ne eq => ne (inj eq))⟩
  by_cases labelCheck : b.word.length = labels.length ∧ labels.Nodup
  · have renamed : b.word.length = (labels.map f).length ∧ (labels.map f).Nodup := by
      simpa only [List.length_map,nodup] using labelCheck
    have traceStart : (StrandTrace.start (b.gaps+1)).relabel f = StrandTrace.start (b.gaps+1) := by
      simp [StrandTrace.start,StrandTrace.relabel,Code.relabel]
    have sweep := fold_relabel f (b.word.zip labels) (StrandTrace.start (b.gaps+1))
    have mapper : (fun entry : Crossing b.gaps × Nat => (entry.1,f entry.2)) = Prod.map id f := by
      funext entry
      cases entry
      rfl
    rw [traceStart,mapper] at sweep
    simp only [braidCode,ite_eq_left labelCheck,ite_eq_left renamed,List.zip_map_right,
      sweep,StrandTrace.relabel]
    split
    · simp only [relabel_visit_at,Option.map_some,Code.relabel,List.map_flatMap,List.map_reverse]
    · rfl
  · have renamed : ¬ (b.word.length = (labels.map f).length ∧ (labels.map f).Nodup) := by
      simpa only [List.length_map,nodup] using labelCheck
    simp only [braidCode,ite_eq_right labelCheck,ite_eq_right renamed,Option.map_none]

private structure TraceValid (width : Nat) (trace : StrandTrace) : Prop where
  origins_size : trace.origins.size = width
  visits_size : trace.visits.size = width
  origin_lt (i : Nat) (inside : i < width) : trace.origins[i]! < width
  origin_inj {i j : Nat} (hi : i < width) (hj : j < width) : trace.origins[i]! = trace.origins[j]! → i = j

private theorem start_valid (width : Nat) : TraceValid width (StrandTrace.start width) := by
  refine ⟨by simp [StrandTrace.start],by simp [StrandTrace.start],?_,?_⟩
  · intro i hi
    rwa [start_origins_at _ _ hi]
  · intro i j hi hj
    simp only [start_origins_at _ _ hi,start_origins_at _ _ hj,imp_self]

private theorem cross_valid (trace : StrandTrace) (entry : Crossing n × Nat)
    (valid : TraceValid (n+1) trace) : TraceValid (n+1) (trace.cross entry) := by
  refine ⟨(cross_origins_size _ _).trans valid.origins_size,by simpa [StrandTrace.cross] using valid.visits_size,?_,?_⟩
  · intro i hi
    rw [cross_origins_at _ _ valid.origins_size]
    exact valid.origin_lt _ (follow_valid [entry.1.index] i hi)
  · intro i j hi hj same
    rw [cross_origins_at _ _ valid.origins_size,cross_origins_at _ _ valid.origins_size] at same
    have old := valid.origin_inj (follow_valid [entry.1.index] i hi) (follow_valid [entry.1.index] j hj) same
    have again := congrArg (swap entry.1.index.val) old
    simpa only [follow,List.foldl_cons,List.foldl_nil,swap_involutive] using again

private theorem cross_visits_at (trace : StrandTrace) (entry : Crossing n × Nat)
    (valid : TraceValid (n+1) trace) (j : Nat) (inside : j < n+1) :
    (trace.cross entry).visits[trace.origins[j]!]!.reverse =
      trace.visits[trace.origins[j]!]!.reverse ++ visitAt entry j := by
  let i := entry.1.index.val
  let left := trace.origins[i]!
  let right := trace.origins[i+1]!
  let origin := trace.origins[j]!
  let visits := trace.visits
  let a := crossingVisit entry false
  let b := crossingVisit entry true
  have hi : i < n+1 := by have := entry.1.index.isLt; omega
  have hi' : i+1 < n+1 := by have := entry.1.index.isLt; omega
  have apart : left ≠ right := fun same => by have eq := valid.origin_inj hi hi' same; omega
  have leftBound : left < visits.size := valid.visits_size ▸ valid.origin_lt i hi
  have rightBound : right < visits.size := valid.visits_size ▸ valid.origin_lt (i+1) hi'
  change (((visits.set! left (a :: visits[left]!)).set! right (b :: visits[right]!))[origin]!).reverse = _
  by_cases onLeft : j = i
  · have same : origin = left := congrArg (fun k : Nat => trace.origins[k]!) onLeft
    rw [same,Array.getElem!_set!_ne _ _ _ _ apart.symm,Array.getElem!_set!_self _ _ _ leftBound,
      List.reverse_cons]
    change visits[left]!.reverse ++ [a] = visits[origin]!.reverse ++ visitAt entry j
    rw [same]
    simp [visitAt,onLeft,i,a]
  · by_cases onRight : j = i+1
    · have same : origin = right := congrArg (fun k : Nat => trace.origins[k]!) onRight
      rw [same,Array.getElem!_set!_self _ _ _ (by simpa using rightBound),List.reverse_cons]
      change visits[right]!.reverse ++ [b] = visits[origin]!.reverse ++ visitAt entry j
      rw [same]
      simp [visitAt,onRight,i,b]
    · have first : left ≠ origin := fun same => onLeft (valid.origin_inj hi inside same).symm
      have second : right ≠ origin := fun same => onRight (valid.origin_inj hi' inside same).symm
      rw [Array.getElem!_set!_ne _ _ _ _ second,Array.getElem!_set!_ne _ _ _ _ first]
      change visits[origin]!.reverse = visits[origin]!.reverse ++ visitAt entry j
      simp [visitAt,onLeft,onRight,i]

private theorem fold_strandVisits (entries : List (Crossing n × Nat)) (trace : StrandTrace)
    (valid : TraceValid (n+1) trace) (j : Nat) (inside : j < n+1) :
    (entries.foldl StrandTrace.cross trace).visits[trace.origins[j]!]!.reverse =
      trace.visits[trace.origins[j]!]!.reverse ++ strandVisits entries j := by
  induction entries generalizing trace j with
  | nil => simp [strandVisits]
  | cons entry rest ih =>
    let k := swap entry.1.index.val j
    have same : (trace.cross entry).origins[k]! = trace.origins[j]! := by
      rw [cross_origins_at _ _ valid.origins_size]
      exact congrArg (fun i => trace.origins[i]!) (swap_involutive _ _)
    have moved := ih (trace.cross entry) (cross_valid trace entry valid) k (follow_valid [entry.1.index] j inside)
    rw [same,cross_visits_at trace entry valid j inside] at moved
    simpa only [List.foldl_cons,strandVisits,List.append_assoc,k] using moved

private theorem flatten_set_cons (lists : List Code) (i : Nat) (hi : i < lists.length) (e : Event) :
    ((lists.set i (e :: lists[i])).flatten).Perm (e :: lists.flatten) := by
  induction lists generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.set_cons_succ,List.getElem_cons_succ,List.flatten_cons]
      exact ((ih i (by simpa using hi)).append_left head).trans List.perm_middle

private theorem flatten_write (visits : Array Code) (i : Nat) (hi : i < visits.size) (e : Event) :
    ((visits.set! i (e :: visits[i]!)).toList.flatten).Perm (e :: visits.toList.flatten) := by
  rw [Array.toList_set!,getElem!_pos visits i hi,← Array.getElem_toList]
  exact flatten_set_cons visits.toList i (by simpa) e

private theorem cross_visits_perm (trace : StrandTrace) (entry : Crossing n × Nat)
    (valid : TraceValid (n+1) trace) :
    (trace.cross entry).visits.toList.flatten.Perm (crossingVisits entry ++ trace.visits.toList.flatten) := by
  let i := entry.1.index.val
  let left := trace.origins[i]!
  let right := trace.origins[i+1]!
  let leftVisit := crossingVisit entry false
  let rightVisit := crossingVisit entry true
  have hi : i < n+1 := by have := entry.1.index.isLt; omega
  have hi' : i+1 < n+1 := by have := entry.1.index.isLt; omega
  have ne : left ≠ right := fun same => by have eq := valid.origin_inj hi hi' same; omega
  have leftBound : left < trace.visits.size := valid.visits_size ▸ valid.origin_lt i hi
  have rightBound : right < trace.visits.size := valid.visits_size ▸ valid.origin_lt (i+1) hi'
  let updated := trace.visits.set! left (leftVisit :: trace.visits[left]!)
  have sameRight : updated[right]! = trace.visits[right]! := Array.getElem!_set!_ne _ _ _ _ ne
  change ((updated.set! right (rightVisit :: trace.visits[right]!)).toList.flatten).Perm
    (leftVisit :: rightVisit :: trace.visits.toList.flatten)
  rw [← sameRight]
  exact (flatten_write updated right (by simpa [updated] using rightBound) rightVisit).trans
    ((List.Perm.cons rightVisit (flatten_write trace.visits left leftBound leftVisit)).trans (.swap _ _ _))

private theorem fold_visits_perm (entries : List (Crossing n × Nat)) (trace : StrandTrace)
    (valid : TraceValid (n+1) trace) :
    (entries.foldl StrandTrace.cross trace).visits.toList.flatten.Perm
      (entries.flatMap crossingVisits ++ trace.visits.toList.flatten) := by
  induction entries generalizing trace with
  | nil => exact List.Perm.refl _
  | cons entry rest ih =>
    rw [List.foldl_cons,List.flatMap_cons, List.append_assoc]
    exact (ih _ (cross_valid trace entry valid)).trans
      (((cross_visits_perm trace entry valid).append_left _).trans
        (by simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁ := rest.flatMap crossingVisits) (l₂ := crossingVisits entry)).append_right _))

private theorem fold_valid (entries : List (Crossing n × Nat)) (trace : StrandTrace)
    (valid : TraceValid (n+1) trace) : TraceValid (n+1) (entries.foldl StrandTrace.cross trace) := by
  induction entries generalizing trace with
  | nil => exact valid
  | cons entry rest ih => exact ih _ (cross_valid trace entry valid)

private theorem circuit_visits_perm (visits : Array Code) (circuit : List Nat)
    (order : circuit.Perm (List.range visits.size)) :
    (circuit.flatMap fun i => visits[i]!.reverse).Perm visits.toList.flatten := by
  have listed : (List.range visits.size).map (fun i => visits[i]!) = visits.toList := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,Array.getElem_toList,getElem!_pos visits i (by simpa using hj)]
  have reversed (rows : List Code) : (rows.flatMap List.reverse).Perm rows.flatten := by
    induction rows with
    | nil => rfl
    | cons row rest ih => exact (List.reverse_perm row).append ih
  apply (order.flatMap_right (fun i => visits[i]!.reverse)).trans
  rw [← List.flatMap_map,listed]
  exact reversed _

/-- The reader visits each crossing exactly through the two recorded
strand passages. Closure order can permute these visits. -/
theorem braidCode_perm_crossingVisits {b : Braid} {labels : List Nat} {code : Code}
    (found : braidCode b labels = some code) : code.Perm ((b.word.zip labels).flatMap crossingVisits) := by
  have validLabels := (braidCode_isSome_iff b labels).mp (by simp [found])
  let entries := b.word.zip labels
  let trace := entries.foldl StrandTrace.cross (StrandTrace.start (b.gaps+1))
  let next (i : Nat) := (inverseOrigins trace.origins (b.gaps+1))[i]!
  let circuit := orbitPrefix next 0 (b.gaps+1)
  have route := visits_agree (b.word.map Crossing.index) next
    (traceDestinations_at b labels validLabels.1) (start := 0) (by omega) (b.gaps+1)
  have one : cycleCount (b.word.map Crossing.index) = 1 := by
    rw [← componentCount_eq_cycleCount]
    exact validLabels.2.2
  have full : circuit.Nodup ∧ iterateFrom next 0 (b.gaps+1) = 0 := by
    change (orbitPrefix next 0 (b.gaps+1)).Nodup ∧ iterateFrom next 0 (b.gaps+1) = 0
    rw [route.1,route.2]
    exact (fullOrbit_iff_cycleCount_one _).mpr one
  rw [braidCode,ite_eq_left ⟨validLabels.1,validLabels.2.1⟩] at found
  change (if circuit.Nodup ∧ iterateFrom next 0 (b.gaps+1) = 0 then
    some (circuit.flatMap fun i => trace.visits[i]!.reverse) else none) = some code at found
  rw [ite_eq_left full,Option.some.injEq] at found
  have size := (fold_valid entries _ (start_valid (b.gaps+1))).visits_size
  have order : circuit.Perm (List.range trace.visits.size) := by
    rw [size]
    change (orbitPrefix next 0 (b.gaps+1)).Perm _
    rw [route.1]
    exact orbitPrefix_perm_range _ (by simpa only [← route.1] using full.1)
  rw [← found]
  apply (circuit_visits_perm trace.visits circuit order).trans
  simpa [trace,StrandTrace.start] using fold_visits_perm entries _ (start_valid (b.gaps+1))

theorem braidCode_length {b : Braid} {labels : List Nat} {code : Code}
    (found : braidCode b labels = some code) : code.length = 2*b.word.length := by
  have size (entries : List (Crossing b.gaps × Nat)) : (entries.flatMap crossingVisits).length = 2*entries.length := by
    induction entries with
    | nil => rfl
    | cons entry rest ih => simp [crossingVisits,ih]; omega
  have labelSize := ((braidCode_isSome_iff b labels).mp (by simp [found])).1
  rw [(braidCode_perm_crossingVisits found).length_eq,size,List.length_zip,labelSize,Nat.min_self]

theorem crossingVisits_label (entry : Crossing n × Nat) {e : Event} (mem : e ∈ crossingVisits entry) :
    e.crossing = entry.2 := by
  simp only [crossingVisits,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> rfl

theorem crossingVisits_sign (entry : Crossing n × Nat) {e : Event}
    (mem : e ∈ crossingVisits entry) : e.positive = (entry.1.sign == .positive) := by
  simp only [crossingVisits,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl <;> rfl

private theorem crossingVisits_filter (entry : Crossing n × Nat) (label : Nat) :
    (crossingVisits entry).filter (fun e => e.crossing == label) =
      if entry.2 = label then crossingVisits entry else [] := by
  simp [crossingVisits,crossingVisit,List.filter_cons]
  split <;> simp_all

private theorem unique_crossingVisits (entries : List (Crossing n × Nat))
    (unique : (entries.map Prod.snd).Nodup) {entry : Crossing n × Nat} (mem : entry ∈ entries) :
    (entries.flatMap crossingVisits).filter (fun e => e.crossing == entry.2) = crossingVisits entry := by
  induction entries with
  | nil => simp at mem
  | cons head rest ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.filter_append,crossingVisits_filter]
    rcases List.mem_cons.mp mem with rfl | member
    · have empty : (rest.flatMap crossingVisits).filter (fun e => e.crossing == entry.2) = [] := by
        rw [List.filter_flatMap,List.flatMap_eq_nil_iff]
        intro other included
        have distinct : other.2 ≠ entry.2 := fun eq => unused (List.mem_map.mpr ⟨other,included,eq⟩)
        simp [crossingVisits_filter,distinct]
      simp [empty]
    · have distinct : head.2 ≠ entry.2 := fun eq => unused (List.mem_map.mpr ⟨entry,member,eq.symm⟩)
      simp [distinct,ih tail member]

private theorem crossingVisits_wellFormed (entry : Crossing n × Nat) : wellFormed (crossingVisits entry) = true := by
  cases entry with
  | mk c label =>
    cases c with
    | mk index sign => cases sign <;> simp [wellFormed,crossingVisits,crossingVisit,List.count_cons]

/-- A successful braid read has one overpass and one underpass of the
same sign for each crossing label. -/
theorem braidCode_wellFormed {b : Braid} {labels : List Nat} {code : Code}
    (found : braidCode b labels = some code) : wellFormed code = true := by
  have ⟨size,nodup,_⟩ := (braidCode_isSome_iff b labels).mp (by simp [found])
  let entries := b.word.zip labels
  have unique : (entries.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (Nat.le_of_eq size.symm)]
    exact nodup
  have perm := braidCode_perm_crossingVisits found
  apply List.all_eq_true.mpr
  intro e mem
  obtain ⟨entry,included,visit⟩ := List.mem_flatMap.mp (perm.mem_iff.mp mem)
  have label := crossingVisits_label entry visit
  have same := perm.filter (fun v => v.crossing == e.crossing)
  rw [label,unique_crossingVisits entries unique included] at same
  let opposite := { e with over := !e.over }
  have oppositeLabel : opposite.crossing == entry.2 := by simp [opposite,label]
  have labelMatch : e.crossing == entry.2 := by simp [label]
  have counts := List.all_eq_true.mp (crossingVisits_wellFormed entry) e visit
  simp only [Bool.and_eq_true,beq_iff_eq] at counts ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← List.count_filter (p := fun v : Event => v.crossing == entry.2) (l := code) labelMatch, same.count_eq]
    exact counts.1.1
  · change code.count opposite = 1
    rw [← List.count_filter (p := fun v : Event => v.crossing == entry.2) (l := code) oppositeLabel,
      same.count_eq]
    exact counts.1.2
  · rw [label,same.length_eq]
    rfl

/-- A successful read concatenates the individual strand visits in the
order of the closure orbit of column zero. -/
theorem braidCode_eq_strandVisits {b : Braid} {labels : List Nat} {code : Code}
    (found : braidCode b labels = some code) : code =
      (orbitPrefix (follow (b.word.map Crossing.index)) 0 (b.gaps+1)).flatMap
        (strandVisits (b.word.zip labels)) := by
  have ⟨size,nodup,knot⟩ := (braidCode_isSome_iff b labels).mp (by simp [found])
  let indices := b.word.map Crossing.index
  let entries := b.word.zip labels
  let start := StrandTrace.start (b.gaps+1)
  let trace := entries.foldl StrandTrace.cross start
  let next (i : Nat) := (inverseOrigins trace.origins (b.gaps+1))[i]!
  have route := visits_agree indices next (traceDestinations_at b labels size) (start := 0) (by omega) (b.gaps+1)
  have full : (orbitPrefix (follow indices) 0 (b.gaps+1)).Nodup ∧
      iterateFrom (follow indices) 0 (b.gaps+1) = 0 := by
    apply (fullOrbit_iff_cycleCount_one indices).mpr
    rw [← componentCount_eq_cycleCount b.word]
    exact knot
  rw [braidCode,ite_eq_left ⟨size,nodup⟩] at found
  change (if (orbitPrefix next 0 (b.gaps+1)).Nodup ∧ iterateFrom next 0 (b.gaps+1) = 0 then
    some ((orbitPrefix next 0 (b.gaps+1)).flatMap fun i => trace.visits[i]!.reverse) else none) = some code at found
  rw [route.1,route.2,ite_eq_left full,Option.some.injEq] at found
  rw [← found]
  simp only [List.flatMap_def]
  congr 1
  apply List.map_inj_left.mpr
  intro j member
  have inside := List.mem_range.mp ((orbitPrefix_perm_range indices full.1).mem_iff.mp member)
  have read := fold_strandVisits entries start (start_valid (b.gaps+1)) j inside
  rw [start_origins_at _ _ inside] at read
  have initial : start.visits[j]! = [] := by
    change (Array.replicate (b.gaps+1) ([] : Code))[j]! = []
    rw [getElem!_pos (Array.replicate (b.gaps+1) ([] : Code)) j (by simpa),Array.getElem_replicate]
  simpa only [initial,List.reverse_nil,List.nil_append] using read

/-- A word of nonzero signed one-based generator numbers. -/
def ofSignedWord (gaps : Nat) (w : List Int) : Option Braid := do
  let cs ← w.mapM fun i =>
    if h : i.natAbs-1 < gaps ∧ i ≠ 0 then
      some (⟨⟨i.natAbs-1,h.1⟩, if i < 0 then .negative else .positive⟩ : Crossing gaps)
    else none
  pure ⟨gaps,cs⟩

end Jones.GaussReidemeister
