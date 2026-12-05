import Init.Data.Rat.Lemmas
import Statement

/-!
# Cancellation in a reduced Lee filtration

This is an abstract filtered rational cochain complex. Its graded Euler characteristic is
one and its filtered homology is one-dimensional, although the initial page has rank five.
The construction has a pair of canceling arrows on any prescribed positive page.
-/

namespace Jones.KhovanovLee

inductive Generator where
  | survivor
  | oddSource
  | oddTarget
  | evenSource
  | evenTarget
  deriving DecidableEq

open Generator

def generators : List Generator :=
  [survivor, oddSource, oddTarget, evenSource, evenTarget]

theorem mem_generators (g : Generator) : g ∈ generators := by
  cases g <;> simp [generators]

theorem generators_nodup : generators.Nodup := by decide

theorem initialRank : generators.length = 5 := rfl

def homological : Generator → Int
  | survivor => 0
  | oddSource => 1
  | oddTarget | evenSource => 2
  | evenTarget => 3

def quantum (page : Nat) : Generator → Int
  | survivor => 0
  | oddSource | evenSource => 2
  | oddTarget | evenTarget => 2 + 2 * (page : Int)

theorem quantum_even (page : Nat) (g : Generator) : quantum page g % 2 = 0 := by
  cases g <;> simp [quantum] <;> omega

theorem bidegree_injective {page : Nat} (hpage : 0 < page) {g h : Generator}
    (hi : homological g = homological h) (hq : quantum page g = quantum page h) :
    g = h := by
  cases g <;> cases h <;> simp [homological, quantum] at hi hq ⊢ <;> omega

/-- Coefficients in the quantum variable, using the sign of the homological degree. -/
def eulerCoefficient (page : Nat) (q : Int) : Int :=
  (generators.map fun g =>
    if quantum page g = q then (if homological g % 2 = 0 then 1 else -1) else 0).sum

theorem eulerCoefficient_eq_one (page : Nat) : eulerCoefficient page = oneCoefficient := by
  funext q
  simp [eulerCoefficient, generators, homological, quantum, oneCoefficient]
  split <;> split <;> split <;> omega

abbrev Cochain := Generator → Rat

def basis (g : Generator) : Cochain := fun h => if g = h then 1 else 0

def incoming : Generator → Option Generator
  | oddTarget => some oddSource
  | evenTarget => some evenSource
  | _ => none

def differential (x : Cochain) : Cochain := fun g =>
  match incoming g with
  | none => 0
  | some h => x h

theorem differential_linear (a b : Rat) (x y : Cochain) :
    differential (fun g => a * x g + b * y g) =
      fun g => a * differential x g + b * differential y g := by
  funext g
  cases g <;> simp [differential, incoming, Rat.add_zero]

theorem differential_squared (x : Cochain) : differential (differential x) = fun _ => 0 := by
  funext g
  cases g <;> rfl

theorem differential_on_basis :
    differential (basis survivor) = (fun _ => 0) ∧
    differential (basis oddSource) = basis oddTarget ∧
    differential (basis oddTarget) = (fun _ => 0) ∧
    differential (basis evenSource) = basis evenTarget ∧
    differential (basis evenTarget) = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext g <;> cases g <;> decide

/-- The nonzero entries have the bidegree of the differential on the chosen page. -/
theorem differential_bidegree (page : Nat) {g h : Generator} (entry : incoming g = some h) :
    homological g = homological h + 1 ∧ quantum page g = quantum page h + 2 * (page : Int) := by
  cases g <;> simp [incoming] at entry <;> subst h <;> exact ⟨rfl, rfl⟩

/-- The decreasing quantum filtration by the span of generators in degrees at least p. -/
def inFiltration (page : Nat) (p : Int) (x : Cochain) : Prop :=
  ∀ g, quantum page g < p → x g = 0

theorem differential_raises_filtration (page : Nat) {p : Int} {x : Cochain}
    (hx : inFiltration page p x) :
    inFiltration page (p + 2 * (page : Int)) (differential x) := by
  intro g hg
  cases entry : incoming g with
  | none => simp [differential, entry]
  | some h =>
    simp only [differential, entry]
    have hq := (differential_bidegree page entry).2
    exact hx h (by omega)

theorem basis_inFiltration (page : Nat) (p : Int) (g : Generator) :
    inFiltration page p (basis g) ↔ p ≤ quantum page g := by
  constructor
  · intro hx
    by_cases h : p ≤ quantum page g
    · exact h
    · have hzero := hx g (by omega)
      simp [basis] at hzero
  · intro hp h hh
    by_cases he : g = h
    · subst h
      omega
    · simp [basis, he]

/-- At page r, a representative in quantum filtration p must have differential in
filtration p + 2r. The parameter page is the prescribed length of the two arrows. -/
def hasPageCycle (page r : Nat) (g : Generator) : Prop :=
  ∃ x : Cochain, x g = 1 ∧ inFiltration page (quantum page g) x ∧
    inFiltration page (quantum page g + 2 * (r : Int)) (differential x)

theorem hasPageCycle_iff (page r : Nat) (g : Generator) :
    hasPageCycle page r g ↔ r ≤ page ∨ (g ≠ oddSource ∧ g ≠ evenSource) := by
  obtain ⟨ds, _, dot, _, det⟩ := differential_on_basis
  constructor
  · rintro ⟨x, hx, _, hdx⟩
    by_cases hr : r ≤ page
    · exact Or.inl hr
    · right
      constructor
      · rintro rfl
        have h := hdx oddTarget (by simp [quantum]; omega)
        change x oddSource = 0 at h
        simp [hx] at h
      · rintro rfl
        have h := hdx evenTarget (by simp [quantum]; omega)
        change x evenSource = 0 at h
        simp [hx] at h
  · intro h
    refine ⟨basis g, by simp [basis], (basis_inFiltration ..).2 (Int.le_refl _), ?_⟩
    rcases h with hr | ⟨ho, he⟩
    · intro target htarget
      apply differential_raises_filtration page ((basis_inFiltration ..).2 (Int.le_refl _))
      omega
    · cases g
      · intro target _
        rw [ds]
      · exact (ho rfl).elim
      · intro target _
        rw [dot]
      · exact (he rfl).elim
      · intro target _
        rw [det]

/-- A boundary reaching filtration p before page r comes from filtration p - 2(r-1).
The condition on the leading coordinate records whether it kills this basis slot. -/
def hasEarlierBoundary (page r : Nat) (g : Generator) : Prop :=
  ∃ x : Cochain, differential x g = 1 ∧
    inFiltration page (quantum page g - 2 * (r : Int) + 2) x ∧
    inFiltration page (quantum page g) (differential x)

theorem hasEarlierBoundary_iff (page r : Nat) (g : Generator) :
    hasEarlierBoundary page r g ↔ page < r ∧ (g = oddTarget ∨ g = evenTarget) := by
  obtain ⟨_, dos, _, des, _⟩ := differential_on_basis
  constructor
  · rintro ⟨x, hx, hfx, _⟩
    cases entry : incoming g with
    | none => simp [differential, entry] at hx
    | some h =>
      have hq := (differential_bidegree page entry).2
      have hh : x h = 1 := by simpa [differential, entry] using hx
      constructor
      · by_cases hr : page < r
        · exact hr
        · have hzero := hfx h (by omega)
          simp [hh] at hzero
      · cases g <;> simp_all [incoming]
  · rintro ⟨hr, rfl | rfl⟩
    · refine ⟨basis oddSource, by rw [dos]; simp [basis], (basis_inFiltration ..).2 ?_, ?_⟩
      · simp [quantum]
        omega
      · rw [dos]
        exact (basis_inFiltration ..).2 (Int.le_refl _)
    · refine ⟨basis evenSource, by rw [des]; simp [basis], (basis_inFiltration ..).2 ?_, ?_⟩
      · simp [quantum]
        omega
      · rw [des]
        exact (basis_inFiltration ..).2 (Int.le_refl _)

/-- The leading coordinates of the page quotient, with even quantum indices.
Each slot is one-dimensional before the chosen differential. After it, only the
surviving slot remains. -/
theorem page_support (page r : Nat) (g : Generator) :
    (hasPageCycle page r g ∧ ¬ hasEarlierBoundary page r g) ↔
      r ≤ page ∨ g = survivor := by
  rw [hasPageCycle_iff, hasEarlierBoundary_iff]
  cases g <;> simp <;> omega

def IsCycle (x : Cochain) : Prop := differential x = fun _ => 0

def IsBoundary (x : Cochain) : Prop := ∃ y, differential y = x

theorem isCycle_iff (x : Cochain) :
    IsCycle x ↔ x oddSource = 0 ∧ x evenSource = 0 := by
  constructor
  · intro hx
    exact ⟨congrFun hx oddTarget, congrFun hx evenTarget⟩
  · rintro ⟨hOdd, hEven⟩
    funext g
    cases g <;> simp [differential, incoming, hOdd, hEven]

/-- On cycles, evaluation at the surviving generator has kernel equal to the boundaries. -/
theorem isBoundary_iff {x : Cochain} (hx : IsCycle x) :
    IsBoundary x ↔ x survivor = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hSurvivor
    obtain ⟨hOdd, hEven⟩ := (isCycle_iff x).1 hx
    let y : Cochain := fun g =>
      match g with
      | oddSource => x oddTarget
      | evenSource => x evenTarget
      | _ => 0
    refine ⟨y, ?_⟩
    funext g
    cases g <;> simp [differential, incoming, y, hOdd, hEven, hSurvivor]

/-- The image in homology of filtration p is represented by the surviving coordinate.
It is the full rational line for p ≤ 0 and zero for p > 0. -/
theorem homologyFiltration (page : Nat) (p : Int) (a : Rat) :
    (∃ x : Cochain, IsCycle x ∧ inFiltration page p x ∧ x survivor = a) ↔
      p ≤ 0 ∨ a = 0 := by
  constructor
  · rintro ⟨x, _, hx, ha⟩
    by_cases hp : p ≤ 0
    · exact Or.inl hp
    · exact Or.inr (ha.symm.trans (hx survivor (by change 0 < p; omega)))
  · intro ha
    let x : Cochain := fun g => if g = survivor then a else 0
    refine ⟨x, (isCycle_iff x).2 ⟨rfl, rfl⟩, ?_, rfl⟩
    intro g hg
    cases g <;> simp [x]
    rcases ha with hp | ha
    · change 0 < p at hg
      omega
    · exact ha

end Jones.KhovanovLee
