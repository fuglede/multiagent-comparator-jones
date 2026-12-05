import Proofs.BarNatanColoring
import Proofs.KhovanovLinearization

namespace Jones.Khovanov.BarNatan

open ConcreteCube ChainBasis ResolutionComponents ComponentGraph Pivot
open BarNatanColoring
open Linearization (sum)
open CutPermutation (Coloring)

variable {n : Nat} {word : BraidWord n}

private def setBit {m : Nat} (bits : Fin m → Bool) (atIndex : Fin m) (value : Bool) : Fin m → Bool :=
  fun i => if i = atIndex then value else bits i

private theorem color_setBit (s : State word) (i : Fin word.length) (value : Bool)
    (allowed : free word s.color i = true) :
    Coloring (closedEdges (rows word (setBit s.bits i value))) s.color := by
  obtain ⟨closes, each⟩ := (coloring_iff_rows word s.bits s.color).mp s.colored
  apply (coloring_iff_rows _ _ _).mpr ⟨closes, ?_⟩
  intro j
  by_cases same : j = i
  · subst j
    have both := Bool.and_eq_true_iff.mp allowed
    cases value <;> simp [setBit, both.1, both.2]
  · simpa only [setBit, ite_eq_right same] using each j

/-- Change a free coordinate while retaining the same idempotent coloring. -/
def setState (s : State word) (i : Fin word.length) (value : Bool) : State word :=
  if allowed : free word s.color i = true then
    let bits := setBit s.bits i value
    ⟨bits, readColor (closedComponents (rows word bits)) s.color,
      readColor_mem _ (fun h => color_setBit s i value allowed h) s.marked⟩
  else s

@[simp] theorem setState_color (s : State word) (i : Fin word.length) (value : Bool) :
    (setState s i value).color = s.color := by
  unfold setState
  split
  · rename_i allowed
    exact vertexColor_readColor _ (fun h => color_setBit s i value allowed h) s.marked
      (by simpa [rows] using s.padding)
  · rfl

theorem setState_bits (s : State word) (i : Fin word.length) (value : Bool) :
    (setState s i value).bits =
      if free word s.color i then setBit s.bits i value else s.bits := by
  by_cases allowed : free word s.color i = true <;> simp [setState, allowed]

theorem setState_bits_at (s : State word) (i : Fin word.length) (value : Bool)
    (allowed : free word s.color i = true) : (setState s i value).bits i = value := by
  simp [setState_bits, setBit, allowed]

theorem setState_bits_other (s : State word) {i j : Fin word.length} (value : Bool)
    (ne : j ≠ i) : (setState s i value).bits j = s.bits j := by
  rw [setState_bits]
  split <;> simp [setBit, ne]

theorem setState_current (s : State word) (i : Fin word.length) :
    setState s i (s.bits i) = s := by
  apply State.ext_by_bits_color _ (setState_color _ _ _)
  funext j
  by_cases eq : j = i
  · subst j
    rw [setState_bits]
    split <;> simp [setBit]
  · exact setState_bits_other _ _ eq

theorem setState_twice (s : State word) (i : Fin word.length) (a b : Bool) :
    setState (setState s i a) i b = setState s i b := by
  apply State.ext_by_bits_color
  · funext j
    by_cases same : j = i
    · subst j
      by_cases good : free word s.color i = true
      · have good' : free word (setState s i a).color i = true := by simpa using good
        rw [setState_bits_at _ _ _ good', setState_bits_at _ _ _ good]
      · simp [setState, good]
    · rw [setState_bits_other _ _ same, setState_bits_other _ _ same, setState_bits_other _ _ same]
  · simp

theorem setState_comm (s : State word) {i j : Fin word.length} (ne : i ≠ j) (a b : Bool) :
    setState (setState s i a) j b = setState (setState s j b) i a := by
  apply State.ext_by_bits_color
  · funext k
    by_cases hi : k = i
    · subst k
      rw [setState_bits_other _ _ ne]
      by_cases good : free word s.color i = true
      · have good' : free word (setState s j b).color i = true := by simpa using good
        rw [setState_bits_at _ _ _ good', setState_bits_at _ _ _ good]
      · simp only [setState_bits, setState_color, ite_eq_right good]
        split <;> simp [setBit, ne]
    · by_cases hj : k = j
      · subst k
        rw [setState_bits_other _ _ ne.symm]
        by_cases good : free word s.color j = true
        · have good' : free word (setState s i a).color j = true := by simpa using good
          rw [setState_bits_at _ _ _ good', setState_bits_at _ _ _ good]
        · simp only [setState_bits, setState_color, ite_eq_right good]
          split <;> simp [setBit, ne.symm]
      · rw [setState_bits_other _ _ hj, setState_bits_other _ _ hi,
          setState_bits_other _ _ hi, setState_bits_other _ _ hj]
  · simp

def firstFree (s : State word) : Option (Fin word.length) :=
  (List.finRange word.length).find? (free word s.color)

@[simp] theorem firstFree_setState (s : State word) (i : Fin word.length) (value : Bool) :
    firstFree (setState s i value) = firstFree s := by simp [firstFree]

theorem firstFree_none_iff (s : State word) :
    firstFree s = none ↔ ∀ i, free word s.color i = false := by
  simp [firstFree, List.find?_eq_none]

theorem firstFree_some_is_free {s : State word} {i : Fin word.length}
    (h : firstFree s = some i) : free word s.color i = true :=
  List.find?_some h

def downFlag (s : State word) (i : Fin word.length) : Bool :=
  s.bits i && free word s.color i

theorem downFlag_set_other (s : State word) {i j : Fin word.length} (value : Bool)
    (ne : j ≠ i) : downFlag (setState s i value) j = downFlag s j := by
  simp [downFlag, setState_bits_other _ _ ne]

theorem downFlag_set_at (s : State word) (i : Fin word.length) (value : Bool)
    (allowed : free word s.color i = true) :
    downFlag (setState s i value) i = value := by
  simp [downFlag, setState_bits_at _ _ _ allowed, allowed]

/-- In the idempotent basis, a nonzero entry changes one free bit and
keeps the coloring fixed. Read the differential by summing predecessors. -/
def differential (v : Vector (State word)) (t : State word) : Bool :=
  sum (List.finRange word.length) fun i => downFlag t i && v (setState t i false)

private theorem sum_square_of_symmetric_zero_diag (xs : List α) (f : α → α → Bool)
    (diag : ∀ a, f a a = false) (symm : ∀ a b, f a b = f b a) :
    sum xs (fun a => sum xs (f a)) = false := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [Linearization.sum_cons, diag, Bool.false_xor]
    rw [Linearization.sum_xor, ih, Bool.xor_false]
    have same : sum rest (f a) = sum rest (fun b => f b a) :=
      Linearization.sum_congr fun b _ => symm a b
    rw [same, Bool.xor_self]

theorem differential_square (v : Vector (State word)) :
    differential (differential v) = zero := by
  funext t
  let term (i j : Fin word.length) :=
    downFlag t i && (downFlag (setState t i false) j &&
      v (setState (setState t i false) j false))
  have expanded : differential (differential v) t =
      sum (List.finRange word.length) (fun i => sum (List.finRange word.length) (term i)) := by
    unfold differential
    apply Linearization.sum_congr
    intro i _
    exact (Linearization.sum_and_left _ _ _).symm
  rw [expanded]
  change sum _ _ = false
  apply sum_square_of_symmetric_zero_diag
  · intro i
    by_cases active : downFlag t i = true
    · have good := (Bool.and_eq_true_iff.mp active).2
      simp [term, active, downFlag_set_at _ _ _ good]
    · have off := Bool.eq_false_iff.mpr active
      simp [term, off]
  · intro i j
    by_cases equal : i = j
    · subst j
      rfl
    · unfold term
      rw [downFlag_set_other _ _ (Ne.symm equal), downFlag_set_other _ _ equal,
        setState_comm _ equal, Bool.and_left_comm]

def complex (word : BraidWord n) : Complex (State word) where
  d := differential
  map_zero := by
    funext t
    simp [differential, zero]
  map_add u v := by
    funext t
    simp only [differential, add, Bool.and_xor_distrib_left, Linearization.sum_xor]
  square_zero := differential_square

/-- On each fixed coloring, contract at its first free coordinate. -/
def contraction (v : Vector (State word)) (t : State word) : Bool :=
  match firstFree t with
  | none => false
  | some i => !t.bits i && v (setState t i true)

@[simp] theorem contraction_zero : contraction (word := word) zero = zero := by
  funext t
  unfold contraction
  split <;> simp [zero]

def project (v : Vector (State word)) (t : State word) : Bool :=
  if firstFree t = none then v t else false

theorem project_differential (v : Vector (State word)) : project (differential v) = zero := by
  funext t
  by_cases isolated : firstFree t = none
  · have forced := (firstFree_none_iff t).mp isolated
    simp [project, isolated, differential, downFlag, forced, zero]
  · simp [project, isolated, zero]

/-- Lower the free coordinate selected on each fixed coloring. -/
def contractSelected (choose : State word → Option (Fin word.length))
    (v : Vector (State word)) (t : State word) : Bool :=
  match choose t with
  | none => false
  | some i => !t.bits i && v (setState t i true)

def projectSelected (choose : State word → Option (Fin word.length))
    (v : Vector (State word)) (t : State word) : Bool :=
  if choose t = none then v t else false

/-- Contract along any choice of free coordinate that depends only on the coloring. -/
theorem contractSelected_identity (choose : State word → Option (Fin word.length))
    (stable : ∀ s j b, choose (setState s j b) = choose s)
    (selected : ∀ s i, choose s = some i → free word s.color i = true)
    (v : Vector (State word)) :
    add (differential (contractSelected choose v)) (contractSelected choose (differential v)) =
      add v (projectSelected choose v) := by
  funext t
  cases hFree : choose t with
  | none =>
    simp [add, projectSelected, differential, contractSelected, stable, hFree]
  | some i =>
    have good : free word t.color i = true := selected t i hFree
    let ns := List.finRange word.length
    let dh (j : Fin word.length) :=
      downFlag t j && (!(setState t j false).bits i && v (setState (setState t j false) i true))
    let hd (j : Fin word.length) :=
      !t.bits i && (downFlag (setState t i true) j && v (setState (setState t i true) j false))
    have evalDH : differential (contractSelected choose v) t = sum ns dh := by
      simp [differential, contractSelected, stable, hFree, ns, dh]
    have evalHD : contractSelected choose (differential v) t = sum ns hd := by
      simp only [contractSelected, hFree, differential, ns, hd, Linearization.sum_and_left]
    change (differential (contractSelected choose v) t ^^ contractSelected choose (differential v) t) =
      (v t ^^ projectSelected choose v t)
    rw [evalDH, evalHD, ← Linearization.sum_xor]
    have cancel (j : Fin word.length) : (dh j ^^ hd j) = ((i == j) && v t) := by
      by_cases same : j = i
      · subst j
        simp only [dh, hd, setState_bits_at _ _ _ good,
          Bool.not_false, Bool.true_and, setState_twice, downFlag, good, Bool.and_true,
          beq_self_eq_true]
        cases hi : t.bits i
        · have hs : setState t i false = t := hi ▸ setState_current t i
          simp [hs, good]
        · have hs : setState t i true = t := hi ▸ setState_current t i
          simp [hs, good]
      · have neEq : (i == j) = false :=
          Bool.eq_false_iff.mpr (fun eq => same (beq_iff_eq.mp eq).symm)
        simp only [dh, hd, setState_bits_other _ _ (Ne.symm same), downFlag_set_other _ _ same,
          setState_comm _ same, neEq, Bool.false_and]
        rw [Bool.and_left_comm, Bool.xor_self]
    rw [Linearization.sum_congr (fun j _ => cancel j)]
    have delta := Linearization.sum_coefficient ns (List.nodup_finRange _)
      (by intro j; simp [ns]) [i] (fun _ => v t)
    simpa [Linearization.coefficient, projectSelected, hFree] using delta

/-- The first-free-coordinate contraction retains precisely the isolated colorings. -/
theorem contraction_identity (v : Vector (State word)) :
    add (differential (contraction v)) (contraction (differential v)) =
      add v (project v) :=
  contractSelected_identity firstFree firstFree_setState (fun _ _ h => firstFree_some_is_free h) v

private theorem differential_at_forced (v : Vector (State word)) {t : State word}
    (isolated : firstFree t = none) : differential v t = false := by
  have forced := (firstFree_none_iff t).mp isolated
  simp [differential, downFlag, forced]

private theorem project_eq (v : Vector (State word)) :
    project v = add v (add ((complex word).d (contraction v)) (contraction ((complex word).d v))) := by
  change project v = add v (add (differential (contraction v)) (contraction (differential v)))
  rw [contraction_identity]
  funext t
  change _ = (v t ^^ (v t ^^ project v t))
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem project_is_cycle (v : Vector (State word)) : (complex word).d (project v) = zero := by
  calc
    _ = project ((complex word).d v) := by
      rw [project_eq v, project_eq ((complex word).d v)]
      simp only [Complex.map_add, Complex.square_zero, contraction_zero, zero_add, add_zero]
    _ = zero := project_differential v

private theorem firstFree_canonical (word : BraidWord n) :
    firstFree (canonical word) = none :=
  (firstFree_none_iff _).mpr (canonical_forced word)

private theorem project_from_canonical (b : Braid) (knot : IsKnot b) (v : Vector (State b.word)) :
    project (fun _ => v (canonical b.word)) = project v := by
  funext t
  by_cases isolated : firstFree t = none
  · have eq := eq_canonical_of_knot_of_forced b knot t ((firstFree_none_iff t).mp isolated)
    rw [eq]
    rfl
  · simp [project, isolated]

/-- The canonical knot coordinate is unchanged on passing to homology. -/
def canonicalCoefficient (b : Braid) (h : (complex b.word).Homology) : Bool :=
  Quotient.lift (fun x => x.val (canonical b.word))
    (by
      rintro x y ⟨v, boundary⟩
      have atMark := congrFun boundary (canonical b.word)
      change differential v (canonical b.word) =
        (x.val (canonical b.word) ^^ y.val (canonical b.word)) at atMark
      rw [differential_at_forced _ (firstFree_canonical b.word)] at atMark
      cases hx : x.val (canonical b.word) <;> cases hy : y.val (canonical b.word) <;> simp_all)
    h

/-- The projected coordinate vector represents the canonical class. -/
def classOfCoefficient (b : Braid) (value : Bool) : (complex b.word).Homology :=
  Quotient.mk _ ⟨project (fun _ => value), project_is_cycle _⟩

theorem canonicalCoefficient_classOfCoefficient (b : Braid) (value : Bool) :
    canonicalCoefficient b (classOfCoefficient b value) = value := by
  change (project (fun _ : State b.word => value)) (canonical b.word) = value
  simp [project, firstFree_canonical]

/-- The reduced idempotent Bar–Natan complex of a knot has one surviving
coordinate. The contraction is explicit on the other colorings. -/
theorem classOfCoefficient_canonicalCoefficient (b : Braid) (knot : IsKnot b)
    (h : (complex b.word).Homology) :
    classOfCoefficient b (canonicalCoefficient b h) = h := by
  refine Quotient.inductionOn h (fun x => ?_)
  apply Quotient.sound
  refine ⟨contraction x.val, ?_⟩
  change (complex b.word).d (contraction x.val) =
    add (project (fun _ : State b.word => x.val (canonical b.word))) x.val
  rw [project_from_canonical b knot, project_eq, x.property, contraction_zero, add_zero]
  funext s
  change _ = ((x.val s ^^ (complex b.word).d (contraction x.val) s) ^^ x.val s)
  rw [Bool.xor_right_comm, Bool.xor_self, Bool.false_xor]

end Jones.Khovanov.BarNatan
