import Proofs.KhovanovLinearizedCube

/-!
# Terminating cancellation of the finite reduced braid complex

At each step retain the pivot's surviving coordinates and cache the
new matrix entries. Stop when every coefficient of the smaller
differential is zero.
-/

namespace Jones.Khovanov.Pivot

namespace Complex

def addCycles (d : Complex α) (u v : d.Cycle) : d.Cycle :=
  ⟨add u.val v.val, by simp [u.property, v.property]⟩

/-- Sum homology classes by summing cycle representatives over F₂. -/
def addClasses (d : Complex α) (a b : d.Homology) : d.Homology :=
  Quotient.liftOn₂ a b (fun u v => Quotient.mk _ (d.addCycles u v)) (by
    rintro u v u' v' ⟨x, hx⟩ ⟨y, hy⟩
    apply Quotient.sound
    refine ⟨add x y, ?_⟩
    change d.d (add x y) = add (add u.val v.val) (add u'.val v'.val)
    rw [d.map_add, hx, hy]
    funext a
    simp [add, Bool.xor_left_comm])

end Complex

namespace Entry

variable [DecidableEq α] {d : Complex α} (e : Entry d)

theorem onHomology_add (a b : e.reduced.Homology) :
    e.onHomology (e.reduced.addClasses a b) = d.addClasses (e.onHomology a) (e.onHomology b) := by
  refine Quotient.inductionOn₂ a b (fun u v => ?_)
  apply congrArg (Quotient.mk d.homologySetoid)
  apply Subtype.ext
  exact e.inclusion_add u.val v.val

theorem fromHomology_add (a b : d.Homology) :
    e.fromHomology (d.addClasses a b) = e.reduced.addClasses (e.fromHomology a) (e.fromHomology b) := by
  refine Quotient.inductionOn₂ a b (fun u v => ?_)
  apply congrArg (Quotient.mk e.reduced.homologySetoid)
  apply Subtype.ext
  exact e.retract_add u.val v.val

end Entry
end Jones.Khovanov.Pivot

namespace Jones.Khovanov.Reduction

open Pivot
open Linearization (sum)

private def up (q : Int × Int) : Int × Int := (q.1 + 1, q.2)
private def down (q : Int × Int) : Int × Int := (q.1 - 1, q.2)

private theorem up_down (q : Int × Int) : up (down q) = q := by simp [up, down]
private theorem down_up (q : Int × Int) : down (up q) = q := by simp [up, down]

abbrev Matrix (α : Type) := List (α × List (α × Bool))

def readEntry [DecidableEq α] (matrix : Matrix α) (s t : α) : Bool :=
  (((matrix.lookup s).getD []).lookup t).getD false

/-- A finite graded complex together with its matrix in the given basis. -/
structure FiniteComplex where
  Index : Type
  indexDecEq : DecidableEq Index
  nodes : List Index
  complete : ∀ x, x ∈ nodes
  nodup : nodes.Nodup
  differential : Complex Index
  degree : Index → Int × Int
  shift : ∀ {q} {v}, supportedIn degree q v →
    supportedIn degree (q.1 + 1, q.2) (differential.d v)
  columns : Matrix Index
  columns_correct : ∀ s t, @readEntry Index indexDecEq columns s t =
    differential.d (@basis Index indexDecEq s) t

namespace FiniteComplex

instance (c : FiniteComplex) : DecidableEq c.Index := c.indexDecEq

def degreeTable (c : FiniteComplex) : BigradedBasis := c.nodes.map c.degree

def coefficient (c : FiniteComplex) (s t : c.Index) : Bool := readEntry c.columns s t

theorem coefficient_eq (c : FiniteComplex) (s t : c.Index) :
    c.coefficient s t = c.differential.d (basis s) t :=
  c.columns_correct s t

theorem basis_supported [DecidableEq α] (grade : α → γ) (s : α) :
    supportedIn grade (grade s) (basis s) := by
  intro t h
  have ne : s ≠ t := fun ht => h (congrArg grade ht.symm)
  simp [basis, ne]

theorem degree_of_nonzero (c : FiniteComplex) {s t : c.Index} (h : c.coefficient s t = true) :
    c.degree t = up (c.degree s) := by
  by_cases same : c.degree t = up (c.degree s)
  · exact same
  · have hz := c.shift (basis_supported c.degree s) t same
    rw [c.coefficient_eq, hz] at h
    contradiction

private def entryAt (c : FiniteComplex) (s t : c.Index) : Option (Entry c.differential) :=
  if h : c.coefficient s t = true then
    some ⟨s, t, by
      intro eq
      have degree := c.degree_of_nonzero h
      rw [eq] at degree
      have fst := congrArg Prod.fst degree
      unfold up at fst
      omega,
      (c.coefficient_eq s t).symm.trans h⟩
  else none

private theorem mem_of_lookup_true [DecidableEq α] {column : List (α × Bool)} {t : α}
    (hit : (column.lookup t).getD false = true) : (t,true) ∈ column := by
  cases found : column.lookup t with
  | none => simp [found] at hit
  | some value =>
    simp only [found, Option.getD_some] at hit
    subst value
    obtain ⟨before,after,split,_⟩ := List.lookup_eq_some_iff.mp found
    rw [split]
    exact List.mem_append_right before List.mem_cons_self

/-- Select the first nonzero coefficient in basis order. -/
def findPivot (c : FiniteComplex) : Option (Entry c.differential) :=
  c.nodes.findSome? fun s =>
    if ((c.columns.lookup s).getD []).any Prod.snd then c.nodes.findSome? (c.entryAt s)
    else none

private theorem findPivot_eq_scan (c : FiniteComplex) :
    c.findPivot = (c.nodes.findSome? fun s => c.nodes.findSome? (c.entryAt s)) := by
  unfold findPivot
  congr 1
  funext s
  split
  · rfl
  next empty =>
    symm
    apply List.findSome?_eq_none_iff.mpr
    intro t _
    have zero : c.coefficient s t ≠ true := by
      intro hit
      exact empty (List.any_eq_true.mpr ⟨(t,true), mem_of_lookup_true hit, rfl⟩)
    simp [entryAt, zero]

private theorem coefficient_zero_of_no_pivot (c : FiniteComplex)
    (noneFound : c.findPivot = none) (s t : c.Index) : c.coefficient s t = false := by
  rw [findPivot_eq_scan] at noneFound
  have noneInRow := List.findSome?_eq_none_iff.mp noneFound s (c.complete s)
  have noEntry := List.findSome?_eq_none_iff.mp noneInRow t (c.complete t)
  cases hz : c.coefficient s t
  · rfl
  · simp [entryAt, hz] at noEntry

private def sumVectors (nodes : List α) (terms : α → Vector β) : Vector β :=
  fun i => sum nodes (fun s => terms s i)

private theorem sumVectors_cons (s : α) (nodes : List α) (terms : α → Vector β) :
    sumVectors (s :: nodes) terms = add (terms s) (sumVectors nodes terms) := rfl

private theorem differential_sumVectors (d : Complex β) (nodes : List α) (terms : α → Vector β) :
    d.d (sumVectors nodes terms) = sumVectors nodes (fun s => d.d (terms s)) := by
  induction nodes with
  | nil => exact d.map_zero
  | cons s rest ih => rw [sumVectors_cons, sumVectors_cons, d.map_add, ih]

private theorem sum_of_basis [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ s, s ∈ nodes) (v : Vector α) :
    sumVectors nodes (fun s => scale (v s) (basis s)) = v := by
  funext t
  have term (s : α) :
      scale (v s) (basis s) t = (Linearization.coefficient [t] s && v s) := by
    change (v s && decide (s = t)) = _
    by_cases h : s = t
    · subst s
      simp [Linearization.coefficient]
    · have cmp : (t == s) = false := Bool.eq_false_iff.mpr (fun he => h (beq_iff_eq.mp he).symm)
      simp [Linearization.coefficient, h, cmp]
  unfold sumVectors
  rw [Linearization.sum_congr (fun s _ => term s),
    Linearization.sum_coefficient nodes nd complete]
  simp

/-- Matrix multiplication on a finite basis computes the differential. -/
theorem differential_columns [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ s, s ∈ nodes) (d : Complex α) (v : Vector α) (t : α) :
    d.d v t = sum nodes (fun s => v s && d.d (basis s) t) := by
  have h := (congrArg d.d (sum_of_basis nodes nd complete v)).symm
  rw [differential_sumVectors] at h
  rw [congrFun h t]
  apply Linearization.sum_congr
  intro s _
  change d.d (scale (v s) (basis s)) t = _
  rw [d.map_scale]
  rfl

theorem differential_eq_zero_of_columns_zero (c : FiniteComplex) (d : Complex c.Index)
    (columns : ∀ s t, d.d (basis s) t = false) (v : Vector c.Index) : d.d v = zero := by
  funext t
  simp [differential_columns c.nodes c.nodup c.complete d v t, columns, zero]

/-- An additive Boolean-valued functional is determined by its values on the basis. -/
theorem evaluate_columns [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ s, s ∈ nodes) (evaluate : Vector α → Bool)
    (linear : ∀ u v, evaluate (add u v) = (evaluate u ^^ evaluate v)) (v : Vector α) :
    evaluate v = sum nodes (fun s => v s && evaluate (basis s)) := by
  have onZero : evaluate zero = false := by
    have h := linear zero zero
    simpa using h
  have sums (list : List α) (f : α → Vector α) :
      evaluate (sumVectors list f) = sum list (fun s => evaluate (f s)) := by
    induction list with
    | nil => exact onZero
    | cons s list ih => rw [sumVectors_cons, linear, ih, Linearization.sum_cons]
  have h := congrArg evaluate (sum_of_basis nodes nd complete v).symm
  rw [h, sums]
  apply Linearization.sum_congr
  intro s _
  cases eq : v s <;> simp [onZero]

/-- A linear differential on this finite basis vanishes if all its columns vanish. -/
theorem differential_eq_zero_of_zero_columns (c : FiniteComplex) (d : Complex c.Index)
    (columns : ∀ s t, d.d (basis s) t = false) (v : Vector c.Index) : d.d v = zero := by
  funext t
  rw [differential_columns c.nodes c.nodup c.complete]
  simp [columns, zero]

theorem differential_eq_zero_of_no_pivot (c : FiniteComplex) (noneFound : c.findPivot = none)
    (v : Vector c.Index) : c.differential.d v = zero :=
  c.differential_eq_zero_of_zero_columns c.differential (fun s t =>
    (c.coefficient_eq s t).symm.trans (c.coefficient_zero_of_no_pivot noneFound s t)) v

private theorem lookup_map_present [DecidableEq α] (nodes : List α) (f : α → β)
    {x : α} (member : x ∈ nodes) :
    (nodes.map fun a => (a, f a)).lookup x = some (f x) := by
  induction nodes with
  | nil => simp at member
  | cons a rest ih =>
    by_cases h : x = a
    · subst x
      simp
    · have tail : x ∈ rest := (List.mem_cons.mp member).resolve_left h
      have cmp : (x == a) = false := Bool.eq_false_iff.mpr (fun eq => h (beq_iff_eq.mp eq))
      simp [List.lookup_cons, cmp, ih tail]

/-- Evaluate each coefficient once before searching the smaller matrix. -/
def cache (nodes : List α) (entry : α → α → Bool) : Matrix α :=
  nodes.map fun s =>
    let column := entry s
    (s, nodes.map fun t => (t, column t))

theorem cache_correct [DecidableEq α] (nodes : List α) (entry : α → α → Bool)
    (complete : ∀ x, x ∈ nodes) (s t : α) : readEntry (cache nodes entry) s t = entry s t := by
  simp only [readEntry, cache]
  rw [lookup_map_present nodes _ (complete s), Option.getD_some,
    lookup_map_present nodes _ (complete t), Option.getD_some]

private def sparseColumn [DecidableEq α] (support : List α) (entry : α → Bool) : List (α × Bool) :=
  (support.eraseDups.filter entry).map fun t => (t,true)

private theorem lookup_sparseColumn [DecidableEq α] (support : List α) (entry : α → Bool)
    (t : α) (complete : entry t = true → t ∈ support) :
    ((sparseColumn support entry).lookup t).getD false = entry t := by
  unfold sparseColumn
  by_cases hit : entry t = true
  · have member : t ∈ support.eraseDups.filter entry :=
      List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (complete hit), hit⟩
    rw [lookup_map_present _ _ member, Option.getD_some, hit]
  · have miss : ((support.eraseDups.filter entry).map fun t => (t,true)).lookup t = none := by
      apply List.lookup_eq_none_iff.mpr
      intro pair member
      obtain ⟨x, selected, rfl⟩ := List.mem_map.mp member
      apply bne_iff_ne.mpr
      intro same
      exact hit (same ▸ (List.mem_filter.mp selected).2)
    rw [miss, Option.getD_none, Bool.eq_false_iff.mpr hit]

private theorem pivot_degree (c : FiniteComplex) (e : Entry c.differential) :
    c.degree e.target = up (c.degree e.source) :=
  c.degree_of_nonzero ((c.coefficient_eq e.source e.target).trans e.nonzero)

private def updatedEntry (c : FiniteComplex) (e : Entry c.differential)
    (s t : e.Surviving) : Bool :=
  c.coefficient s.val t.val ^^ (c.coefficient s.val e.target && c.coefficient e.source t.val)

private theorem updatedEntry_correct (c : FiniteComplex) (e : Entry c.differential)
    (s t : e.Surviving) :
    updatedEntry c e s t = e.reduced.d (basis s) t := by
  rw [e.reduced_coefficient]
  unfold updatedEntry
  simp only [c.coefficient_eq]

private def updateColumn (c : FiniteComplex) (e : Entry c.differential)
    (pivot column : List (c.Index × Bool)) : List (e.Surviving × Bool) :=
  let correction := if (column.lookup e.target).getD false then pivot else []
  let support := e.remaining (column.map Prod.fst ++ correction.map Prod.fst)
  sparseColumn support fun t =>
    (column.lookup t.val).getD false ^^ (correction.lookup t.val).getD false

private theorem lookup_updateColumn (c : FiniteComplex) (e : Entry c.differential)
    (pivot column : List (c.Index × Bool)) (t : e.Surviving) :
    (@List.lookup e.Surviving Bool instBEqOfDecidableEq t (updateColumn c e pivot column)).getD false =
      ((column.lookup t.val).getD false ^^
        ((column.lookup e.target).getD false && (pivot.lookup t.val).getD false)) := by
  let correction := if (column.lookup e.target).getD false then pivot else []
  let support := e.remaining (column.map Prod.fst ++ correction.map Prod.fst)
  let patched (v : e.Surviving) :=
    (column.lookup v.val).getD false ^^ (correction.lookup v.val).getD false
  have complete (nonzero : patched t = true) : t ∈ support := by
    apply (e.mem_remaining _ t).mpr
    rw [List.mem_append]
    by_cases left : (column.lookup t.val).getD false = true
    · exact .inl (List.mem_map_of_mem (mem_of_lookup_true left))
    · have right := Bool.eq_false_iff.mpr left
      simp only [patched, right, Bool.false_xor] at nonzero
      exact .inr (List.mem_map_of_mem (mem_of_lookup_true nonzero))
  erw [lookup_sparseColumn support patched t complete]
  cases add : (column.lookup e.target).getD false <;> simp [patched, correction, add]

private def updateMatrix (c : FiniteComplex) (e : Entry c.differential) : Matrix e.Surviving :=
  let pivot := (c.columns.lookup e.source).getD []
  c.columns.filterMap fun (s,column) =>
    (e.survivingIndex s).map fun x => (x, updateColumn c e pivot column)

private theorem lookup_survivingColumns (c : FiniteComplex) (e : Entry c.differential)
    (mapColumn : List (c.Index × Bool) → List (e.Surviving × Bool))
    (columns : Matrix c.Index) (s : e.Surviving) :
    @List.lookup e.Surviving (List (e.Surviving × Bool)) instBEqOfDecidableEq s
      (columns.filterMap fun (key,column) => (e.survivingIndex key).map fun x => (x,mapColumn column)) =
      (columns.lookup s.val).map mapColumn := by
  letI : BEq e.Surviving := instBEqOfDecidableEq
  induction columns with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨key,column⟩ := row
    by_cases same : s.val = key
    · subst key
      simp [Entry.survivingIndex, s.property]
    · have off : (s.val == key) = false := Bool.eq_false_iff.mpr (fun equal => same (beq_iff_eq.mp equal))
      by_cases retained : key ≠ e.source ∧ key ≠ e.target
      · have offSubtype : (s == (⟨key,retained⟩ : e.Surviving)) = false :=
          Bool.eq_false_iff.mpr (fun equal => same (congrArg Subtype.val (beq_iff_eq.mp equal)))
        simpa [Entry.survivingIndex, retained, List.lookup_cons, off, offSubtype] using ih
      · simpa [Entry.survivingIndex, retained, List.lookup_cons, off] using ih

private theorem updateMatrix_correct (c : FiniteComplex) (e : Entry c.differential)
    (s t : e.Surviving) : readEntry (updateMatrix c e) s t = updatedEntry c e s t := by
  letI : BEq e.Surviving := instBEqOfDecidableEq
  let patched := updateColumn c e ((c.columns.lookup e.source).getD [])
  have lookup := lookup_survivingColumns c e patched c.columns s
  calc
    readEntry (updateMatrix c e) s t =
        ((((c.columns.lookup s.val).map patched).getD []).lookup t).getD false :=
      congrArg (fun col : Option (List (e.Surviving × Bool)) => ((col.getD []).lookup t).getD false) lookup
    _ = updatedEntry c e s t := by
      simp only [updatedEntry, FiniteComplex.coefficient, readEntry]
      cases found : c.columns.lookup s.val with
      | none => simp
      | some column =>
        simp only [Option.map_some, Option.getD_some]
        exact lookup_updateColumn c e _ column t

/-- Take the certified pivot step and cache the rank-one matrix update on
the retained basis. -/
def remove (c : FiniteComplex) (e : Entry c.differential) : FiniteComplex where
  Index := e.Surviving
  indexDecEq := inferInstance
  nodes := e.remaining c.nodes
  complete := fun a => (e.mem_remaining c.nodes a).mpr (c.complete a.val)
  nodup := e.remaining_nodup c.nodes c.nodup
  differential := e.reduced
  degree := fun a => c.degree a.val
  shift := by
    intro q v hv
    have adjacent : c.degree e.source = down (c.degree e.target) := by
      rw [pivot_degree c e, down_up]
    have included := e.inclusion_supported c.degree up down up_down down_up adjacent c.shift hv
    exact e.retract_supported c.degree up down up_down down_up adjacent c.shift (c.shift included)
  columns := updateMatrix c e
  columns_correct := fun s t => (updateMatrix_correct c e s t).trans (updatedEntry_correct c e s t)

theorem remove_length (c : FiniteComplex) (e : Entry c.differential) :
    (c.remove e).nodes.length + 2 = c.nodes.length :=
  e.remaining_length c.nodes c.nodup (c.complete e.source) (c.complete e.target)

theorem remove_coefficient (c : FiniteComplex) (e : Entry c.differential) (s t : e.Surviving) :
    (c.remove e).coefficient s t = (c.coefficient s.val t.val ^^
      (c.coefficient s.val e.target && c.coefficient e.source t.val)) :=
  (c.remove e).coefficient_eq s t |>.trans (updatedEntry_correct c e s t).symm

theorem remove_euler (c : FiniteComplex) (e : Entry c.differential) (q : Int) :
    rankEulerCoefficient (c.remove e).degreeTable q = rankEulerCoefficient c.degreeTable q :=
  e.remaining_euler c.nodes c.nodup (c.complete e.source) (c.complete e.target)
    c.degree (pivot_degree c e) q

/-- A homology class admits a cycle representative in the given bidegree. -/
def hasDegree (c : FiniteComplex) (q : Int × Int) (h : c.differential.Homology) : Prop :=
  ∃ x : c.differential.Cycle, Quotient.mk _ x = h ∧ supportedIn c.degree q x.val

theorem onHomology_preserves_degree (c : FiniteComplex) (e : Entry c.differential)
    {q : Int × Int} {h : (c.remove e).differential.Homology}
    (graded : (c.remove e).hasDegree q h) : c.hasDegree q (e.onHomology h) := by
  obtain ⟨x, rfl, hx⟩ := graded
  have adjacent : c.degree e.source = down (c.degree e.target) := by
    rw [pivot_degree c e, down_up]
  refine ⟨⟨e.inclusion x.val, ?_⟩, rfl, ?_⟩
  · exact (e.include_chain x.val).symm.trans
      ((congrArg e.inclusion x.property).trans e.inclusion_zero)
  · exact e.inclusion_supported c.degree up down up_down down_up adjacent c.shift hx

theorem fromHomology_preserves_degree (c : FiniteComplex) (e : Entry c.differential)
    {q : Int × Int} {h : c.differential.Homology}
    (graded : c.hasDegree q h) : (c.remove e).hasDegree q (e.fromHomology h) := by
  obtain ⟨x, rfl, hx⟩ := graded
  have adjacent : c.degree e.source = down (c.degree e.target) := by
    rw [pivot_degree c e, down_up]
  refine ⟨⟨e.retract x.val, ?_⟩, rfl, ?_⟩
  · exact (e.retract_chain x.val).symm.trans
      ((congrArg e.retract x.property).trans e.retract_zero)
  · exact e.retract_supported c.degree up down up_down down_up adjacent c.shift hx

end FiniteComplex

/-- The sequence of pivots used to reach a reduced finite complex. -/
inductive PivotPath : FiniteComplex → FiniteComplex → Type 1 where
  | refl (c : FiniteComplex) : PivotPath c c
  | step {c rest : FiniteComplex} (e : Entry c.differential) (tail : PivotPath (c.remove e) rest) :
      PivotPath c rest

/-- A zero-differential complex equipped with the graded homology
comparison and Euler certificate for the original complex. -/
structure NormalForm (input : FiniteComplex) where
  terminal : FiniteComplex
  path : PivotPath input terminal
  zeroDifferential : ∀ v, terminal.differential.d v = zero
  lift : terminal.differential.Homology → input.differential.Homology
  lower : input.differential.Homology → terminal.differential.Homology
  lift_lower : ∀ x, lift (lower x) = x
  lower_lift : ∀ x, lower (lift x) = x
  lift_add : ∀ a b, lift (terminal.differential.addClasses a b) =
    input.differential.addClasses (lift a) (lift b)
  lower_add : ∀ a b, lower (input.differential.addClasses a b) =
    terminal.differential.addClasses (lower a) (lower b)
  lift_degree : ∀ {q x}, terminal.hasDegree q x → input.hasDegree q (lift x)
  lower_degree : ∀ {q x}, input.hasDegree q x → terminal.hasDegree q (lower x)
  euler : ∀ q, rankEulerCoefficient terminal.degreeTable q = rankEulerCoefficient input.degreeTable q
  pivots : Nat
  basisSize : terminal.nodes.length + 2 * pivots = input.nodes.length

def reduceWithin (fuel : Nat) (c : FiniteComplex)
    (bound : c.nodes.length ≤ fuel) : NormalForm c :=
  match h : c.findPivot with
  | none =>
    { terminal := c
      path := .refl c
      zeroDifferential := c.differential_eq_zero_of_no_pivot h
      lift := id
      lower := id
      lift_lower := fun _ => rfl
      lower_lift := fun _ => rfl
      lift_add := fun _ _ => rfl
      lower_add := fun _ _ => rfl
      lift_degree := fun graded => graded
      lower_degree := fun graded => graded
      euler := fun _ => rfl
      pivots := 0
      basisSize := by simp }
  | some e =>
    match fuel with
    | 0 => False.elim (by have size := c.remove_length e; omega)
    | k + 1 =>
      let tail := reduceWithin k (c.remove e) (by have size := c.remove_length e; omega)
      { terminal := tail.terminal
        path := .step e tail.path
        zeroDifferential := tail.zeroDifferential
        lift := fun x => e.onHomology (tail.lift x)
        lower := fun x => tail.lower (e.fromHomology x)
        lift_lower := fun x =>
          (congrArg e.onHomology (tail.lift_lower (e.fromHomology x))).trans
            (e.onHomology_fromHomology x)
        lower_lift := fun x =>
          (congrArg tail.lower (e.fromHomology_onHomology (tail.lift x))).trans (tail.lower_lift x)
        lift_add := fun a b =>
          (congrArg e.onHomology (tail.lift_add a b)).trans (e.onHomology_add (tail.lift a) (tail.lift b))
        lower_add := fun a b =>
          (congrArg tail.lower (e.fromHomology_add a b)).trans
            (tail.lower_add (e.fromHomology a) (e.fromHomology b))
        lift_degree := fun graded => c.onHomology_preserves_degree e (tail.lift_degree graded)
        lower_degree := fun graded => tail.lower_degree (c.fromHomology_preserves_degree e graded)
        euler := fun q => (tail.euler q).trans (c.remove_euler e q)
        pivots := tail.pivots + 1
        basisSize := by
          have tailSize := tail.basisSize
          have stepSize := c.remove_length e
          omega }
termination_by structural fuel

/-- Cancel nonzero matrix entries until the remaining differential is zero.
Each recursive step removes exactly two indices. -/
def reduce (c : FiniteComplex) : NormalForm c :=
  reduceWithin c.nodes.length c (Nat.le_refl _)

namespace NormalForm

variable {input : FiniteComplex} (r : NormalForm input)

/-- Read a homology class as a vector in the zero-differential basis. -/
def coordinates (h : r.terminal.differential.Homology) : Vector r.terminal.Index :=
  Quotient.lift (fun x => x.val) (by
    rintro x y ⟨w, hw⟩
    rw [r.zeroDifferential] at hw
    funext a
    have atA := congrFun hw a
    change false = (x.val a ^^ y.val a) at atA
    cases hx : x.val a <;> cases hy : y.val a <;> simp_all) h

def classOfVector (v : Vector r.terminal.Index) : r.terminal.differential.Homology :=
  Quotient.mk _ ⟨v, r.zeroDifferential v⟩

theorem coordinates_classOfVector (v : Vector r.terminal.Index) :
    r.coordinates (r.classOfVector v) = v := rfl

theorem classOfVector_coordinates (h : r.terminal.differential.Homology) :
    r.classOfVector (r.coordinates h) = h :=
  Quotient.inductionOn h (fun _ => rfl)

theorem coordinates_add (a b : r.terminal.differential.Homology) :
    r.coordinates (r.terminal.differential.addClasses a b) =
      add (r.coordinates a) (r.coordinates b) :=
  Quotient.inductionOn₂ a b (fun _ _ => rfl)

/-- Coordinates on the homology of the original complex, with inverse
given by the surviving cycles. -/
def homologyCoordinates (h : input.differential.Homology) : Vector r.terminal.Index :=
  r.coordinates (r.lower h)

def classOfCoordinates (v : Vector r.terminal.Index) : input.differential.Homology :=
  r.lift (r.classOfVector v)

theorem classOfCoordinates_homologyCoordinates (h : input.differential.Homology) :
    r.classOfCoordinates (r.homologyCoordinates h) = h := by
  rw [classOfCoordinates, homologyCoordinates, r.classOfVector_coordinates, r.lift_lower]

theorem homologyCoordinates_classOfCoordinates (v : Vector r.terminal.Index) :
    r.homologyCoordinates (r.classOfCoordinates v) = v := by
  rw [homologyCoordinates, classOfCoordinates, r.lower_lift, r.coordinates_classOfVector]

theorem homologyCoordinates_add (a b : input.differential.Homology) :
    r.homologyCoordinates (input.differential.addClasses a b) =
      add (r.homologyCoordinates a) (r.homologyCoordinates b) := by
  rw [homologyCoordinates, r.lower_add, r.coordinates_add]
  rfl

theorem coordinates_degree {q : Int × Int} {h : r.terminal.differential.Homology} :
    supportedIn r.terminal.degree q (r.coordinates h) ↔ r.terminal.hasDegree q h := by
  refine Quotient.inductionOn h (fun x => ?_)
  constructor
  · exact fun support => ⟨x, rfl, support⟩
  · rintro ⟨y, eq, hy⟩
    have same := congrArg r.coordinates eq
    change y.val = x.val at same
    change supportedIn r.terminal.degree q x.val
    rw [← same]
    exact hy

theorem homologyCoordinates_degree {q : Int × Int} {h : input.differential.Homology} :
    supportedIn r.terminal.degree q (r.homologyCoordinates h) ↔ input.hasDegree q h := by
  rw [homologyCoordinates, r.coordinates_degree]
  constructor
  · intro graded
    have hLift := r.lift_degree graded
    rw [r.lift_lower] at hLift
    exact hLift
  · exact r.lower_degree

end NormalForm

open ConcreteCube

def ofBraid (b : Braid) : FiniteComplex :=
  let nodes := states b.word
  let outgoing := LinearizedCube.differential b.word
  { Index := State b.word
    indexDecEq := inferInstance
    nodes := nodes
    complete := mem_states
    nodup := states_nodup b.word
    differential := LinearizedCube.complex b.word
    degree := State.bidegree
    shift := LinearizedCube.complex_bidegree
    columns := nodes.map fun s =>
      let images := outgoing s
      (s, FiniteComplex.sparseColumn images (Linearization.coefficient images))
    columns_correct := by
      intro s t
      unfold readEntry
      rw [FiniteComplex.lookup_map_present _ _ (mem_states s), Option.getD_some,
        FiniteComplex.lookup_sparseColumn, LinearizedCube.basis_coefficient]
      intro nonzero
      exact LinearizedCube.nonzero_mem_differential nonzero }

def braidNormalForm (b : Braid) : NormalForm (ofBraid b) :=
  reduce (ofBraid b)

/-- Bidegrees of the surviving homology basis, with multiplicity. -/
def homologyDegrees (b : Braid) : BigradedBasis :=
  (braidNormalForm b).terminal.degreeTable

theorem homology_euler (b : Braid) (q : Int) :
    rankEulerCoefficient (homologyDegrees b) q = reducedChainEulerCoefficient b q :=
  ((braidNormalForm b).euler q).trans (states_euler b q)

theorem jonesCoefficient_of_homology (b : Braid) (q : Int) :
    jonesCoefficient b (-2 * q) = paritySign q * rankEulerCoefficient (homologyDegrees b) q := by
  rw [homology_euler, jonesCoefficient_at_quantumDegree]

/-- A computed parity-pure homology basis with unit Jones polynomial has
exactly one surviving basis element. -/
theorem homology_rank_one_of_unit_of_parityPure (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient)
    (pure : QuantumParityPure (homologyDegrees b)) : (homologyDegrees b).length = 1 :=
  length_eq_one_of_parityPure_unit pure
    ((funext (homology_euler b)).trans ((jonesCoefficient_eq_one_iff b).mp unit))

/-- If the finite homology model has unit Jones polynomial and more than
one surviving generator, some quantum column contains both parities. -/
theorem exists_cancellation_of_unit_of_rank_ne_one (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient)
    (rank : (homologyDegrees b).length ≠ 1) :
    ∃ q, 0 < parityRank (homologyDegrees b) q 0 ∧ 0 < parityRank (homologyDegrees b) q 1 := by
  have impure : ¬ QuantumParityPure (homologyDegrees b) :=
    fun pure => rank (homology_rank_one_of_unit_of_parityPure b unit pure)
  have h := fun every => impure ((quantumParityPure_iff (homologyDegrees b)).mpr every)
  apply Classical.byContradiction
  intro absent
  apply h
  intro q
  by_cases even : parityRank (homologyDegrees b) q 0 = 0
  · exact .inl even
  · apply Or.inr
    by_cases odd : parityRank (homologyDegrees b) q 1 = 0
    · exact odd
    · exact (absent ⟨q, Nat.pos_of_ne_zero even, Nat.pos_of_ne_zero odd⟩).elim

end Jones.Khovanov.Reduction
