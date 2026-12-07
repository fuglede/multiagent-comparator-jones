import Proofs.KhovanovFilteredPivot

/-!
# Filtered cancellation for the three-crossing cube

The two identity maps are the components from the last single smoothing
to the circle's X summand, and from the circle's 1 summand to the all-one
smoothing. The remaining five sectors carry the same cycle equations
after exchanging the two single smoothings and their ordered composites.
-/

namespace Jones.BarNatan.ReidemeisterThree

open Khovanov.Pivot (Above add add_assoc add_comm add_self add_zero zero zero_add)

local infixl:65 " +ᵥ " => add

/-- Boolean cochain vectors over the field of two elements. -/
abbrev Coefficients := Khovanov.Pivot.Vector

/-- The suffix and single-edge maps between the smoothing summands. -/
@[ext] structure Linear (a b : Type) where
  map : Coefficients a → Coefficients b
  map_zero : map zero = zero
  map_add : ∀ x y, map (x +ᵥ y) = map x +ᵥ map y

attribute [simp] Linear.map_zero Linear.map_add

variable {o a b p r : Type}

/-- The eight local smoothing sectors, with the extra circle sector split in two. -/
@[ext] structure Cochains (o a b p r : Type) where
  origin : Coefficients o
  first : Coefficients a
  middle : Coefficients b
  last : Coefficients a
  firstMiddle : Coefficients p
  circleX : Coefficients a
  circleOne : Coefficients a
  middleLast : Coefficients r
  top : Coefficients a

protected def Cochains.zero : Cochains o a b p r :=
  let z (s : Type) : Coefficients s := Khovanov.Pivot.zero
  ⟨z o, z a, z b, z a, z p, z a, z a, z r, z a⟩

/-- Add two sector cochains componentwise. -/
def Cochains.add (v w : Cochains o a b p r) : Cochains o a b p r :=
  ⟨v.origin +ᵥ w.origin, v.first +ᵥ w.first, v.middle +ᵥ w.middle, v.last +ᵥ w.last,
    v.firstMiddle +ᵥ w.firstMiddle, v.circleX +ᵥ w.circleX, v.circleOne +ᵥ w.circleOne,
    v.middleLast +ᵥ w.middleLast, v.top +ᵥ w.top⟩

/-- Coefficients in the five surviving sectors. -/
structure Retained (o a b p r : Type) where
  origin : Coefficients o
  first : Coefficients a
  middle : Coefficients b
  firstMiddle : Coefficients p
  middleLast : Coefficients r

/-- Suffix and local maps determining the surviving cycle equations. -/
@[ext] structure Core (o a b p r : Type) where
  dOrigin : Linear o o
  dFirst : Linear a a
  dMiddle : Linear b b
  dFirstMiddle : Linear p p
  dMiddleLast : Linear r r
  originFirst : Linear o a
  originMiddle : Linear o b
  firstFirstMiddle : Linear a p
  middleFirstMiddle : Linear b p
  firstMiddleLast : Linear a r
  middleMiddleLast : Linear b r

/-- The entire cube differential in the monomial circle coordinates. -/
structure Model (o a b p r : Type) extends Core o a b p r where
  firstCircleOne : Linear a a
  lastCircleOne : Linear a a
  firstMiddleTop : Linear p a
  circleXTop : Linear a a
  middleLastTop : Linear r a

def Model.d (m : Model o a b p r) (v : Cochains o a b p r) : Cochains o a b p r :=
  ⟨m.dOrigin.map v.origin,
    m.dFirst.map v.first +ᵥ m.originFirst.map v.origin,
    m.dMiddle.map v.middle +ᵥ m.originMiddle.map v.origin,
    m.dFirst.map v.last +ᵥ m.originFirst.map v.origin,
    m.dFirstMiddle.map v.firstMiddle +ᵥ m.firstFirstMiddle.map v.first +ᵥ
      m.middleFirstMiddle.map v.middle,
    m.dFirst.map v.circleX +ᵥ v.first +ᵥ v.last,
    m.dFirst.map v.circleOne +ᵥ m.firstCircleOne.map v.first +ᵥ m.lastCircleOne.map v.last,
    m.dMiddleLast.map v.middleLast +ᵥ m.firstMiddleLast.map v.last +ᵥ
      m.middleMiddleLast.map v.middle,
    m.dFirst.map v.top +ᵥ m.firstMiddleTop.map v.firstMiddle +ᵥ
      m.circleXTop.map v.circleX +ᵥ v.circleOne +ᵥ m.middleLastTop.map v.middleLast⟩

private instance {s : Type} : Std.Associative (add (α := s)) := ⟨add_assoc⟩
private instance {s : Type} : Std.Commutative (add (α := s)) := ⟨add_comm⟩

private theorem Model.d_add (m : Model o a b p r) (v w : Cochains o a b p r) :
    m.d (v.add w) = (m.d v).add (m.d w) := by
  apply Cochains.ext <;> simp only [d, Cochains.add, Linear.map_add] <;> ac_rfl

/-- Filtration degrees of the five retained sectors. The 1 summand and
all-one smoothing have degree two above the X summand at each label. -/
structure Grades (o a b p r : Type) where
  origin : o → Int
  first : a → Int
  middle : b → Int
  firstMiddle : p → Int
  middleLast : r → Int

def Grades.shiftedFirst (g : Grades o a b p r) (x : a) : Int := g.first x + 2

def Grades.above (g : Grades o a b p r) (q : Int) (v : Cochains o a b p r) : Prop :=
  Above g.origin q v.origin ∧ Above g.first q v.first ∧ Above g.middle q v.middle ∧
  Above g.first q v.last ∧ Above g.firstMiddle q v.firstMiddle ∧ Above g.first q v.circleX ∧
  Above g.shiftedFirst q v.circleOne ∧ Above g.middleLast q v.middleLast ∧
  Above g.shiftedFirst q v.top

def Grades.retainedAbove (g : Grades o a b p r) (q : Int) (v : Retained o a b p r) : Prop :=
  Above g.origin q v.origin ∧ Above g.first q v.first ∧ Above g.middle q v.middle ∧
  Above g.firstMiddle q v.firstMiddle ∧ Above g.middleLast q v.middleLast

private theorem above_add {s : Type} {grade : s → Int} {q : Int} {u v : Coefficients s}
    (hu : Above grade q u) (hv : Above grade q v) : Above grade q (u +ᵥ v) := by
  intro x below
  simp [add, hu x below, hv x below]

@[simp] private theorem above_zero {s : Type} (grade : s → Int) (q : Int) :
    Above grade q zero := fun _ _ => rfl

private theorem Grades.add_above {g : Grades o a b p r} {q : Int} {v w : Cochains o a b p r}
    (hv : g.above q v) (hw : g.above q w) : g.above q (v.add w) := by
  rcases hv with ⟨h0, hu, hm, hl, hp, hx, h1, hr, ht⟩
  rcases hw with ⟨k0, ku, kv, kw, kp, kx, k1, kr, kt⟩
  exact ⟨above_add h0 k0, above_add hu ku, above_add hm kv, above_add hl kw,
    above_add hp kp, above_add hx kx, above_add h1 k1, above_add hr kr, above_add ht kt⟩

def Core.cycle (c : Core o a b p r) (v : Retained o a b p r) : Prop :=
  c.dOrigin.map v.origin = zero ∧
  c.dFirst.map v.first +ᵥ c.originFirst.map v.origin = zero ∧
  c.dMiddle.map v.middle +ᵥ c.originMiddle.map v.origin = zero ∧
  c.dFirstMiddle.map v.firstMiddle +ᵥ c.firstFirstMiddle.map v.first +ᵥ
    c.middleFirstMiddle.map v.middle = zero ∧
  c.dMiddleLast.map v.middleLast +ᵥ c.firstMiddleLast.map v.first +ᵥ
    c.middleMiddleLast.map v.middle = zero

private def Cochains.onlyLast (x : Coefficients a) : Cochains o a b p r :=
  { Cochains.zero with last := x }

private def Cochains.onlyCircleOne (x : Coefficients a) : Cochains o a b p r :=
  { Cochains.zero with circleOne := x }

private theorem Model.normalize (m : Model o a b p r) (g : Grades o a b p r)
    (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (filtered : ∀ {q v}, g.above q v → g.above q (m.d v))
    {q : Int} {v : Cochains o a b p r} (support : g.above q v) (cycle : m.d v = Cochains.zero) :
    ∃ w, g.above q w ∧ m.d w = Cochains.zero ∧ w.origin = v.origin ∧
      w.circleX = zero ∧ w.top = zero := by
  let last : Cochains o a b p r := .onlyLast v.circleX
  have lastAbove : g.above q last := by
    simpa [last, Cochains.onlyLast, Cochains.zero, Grades.above] using support.2.2.2.2.2.1
  let w := v.add (m.d last)
  have wAbove := Grades.add_above support (filtered lastAbove)
  have wCycle : m.d w = Cochains.zero := by
    rw [m.d_add, cycle, square]
    rfl
  have wX : w.circleX = zero := by
    simp [w, Cochains.add, Model.d, last, Cochains.onlyLast, Cochains.zero]
  let one : Cochains o a b p r := .onlyCircleOne w.top
  have oneAbove : g.above q one := by
    simpa [one, Cochains.onlyCircleOne, Cochains.zero, Grades.above] using wAbove.2.2.2.2.2.2.2.2
  refine ⟨w.add (m.d one), Grades.add_above wAbove (filtered oneAbove), ?_, ?_, ?_, ?_⟩
  · rw [m.d_add, wCycle, square]
    rfl
  · simp [w, Cochains.add, Model.d, one, Cochains.onlyCircleOne, last, Cochains.onlyLast,
      Cochains.zero]
  · simp [wX, Cochains.add, Model.d, one, Cochains.onlyCircleOne, Cochains.zero]
  · simp [Cochains.add, Model.d, one, Cochains.onlyCircleOne, Cochains.zero]

private theorem equal_of_add_eq_zero {s : Type} {u v : Coefficients s}
    (h : u +ᵥ v = zero) : u = v := by
  have eq := congrArg (· +ᵥ v) h
  rwa [add_assoc, add_self, add_zero, zero_add] at eq

private def Retained.partial (v : Retained o a b p r) : Cochains o a b p r :=
  ⟨v.origin, v.first, v.middle, v.first, v.firstMiddle, zero, zero, v.middleLast, zero⟩

private theorem Model.extend (m : Model o a b p r) (g : Grades o a b p r)
    (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (filtered : ∀ {q v}, g.above q v → g.above q (m.d v))
    {q : Int} {v : Retained o a b p r} (support : g.retainedAbove q v) (cycle : m.toCore.cycle v) :
    ∃ w, g.above q w ∧ m.d w = Cochains.zero ∧ w.origin = v.origin := by
  obtain ⟨h0, hu, hv, hp, hr⟩ := support
  have partialAbove : g.above q v.partial := ⟨h0, hu, hv, hu, hp, above_zero _ _,
    above_zero _ _, hr, above_zero _ _⟩
  have topAbove := (filtered partialAbove).2.2.2.2.2.2.2.2
  let w := { v.partial with circleOne := (m.d v.partial).top }
  have wAbove : g.above q w := ⟨h0, hu, hv, hu, hp, above_zero _ _, topAbove, hr, above_zero _ _⟩
  obtain ⟨c0, cu, cv, cp, cr⟩ := cycle
  have image : m.d w = .onlyCircleOne (m.d w).circleOne := by
    apply Cochains.ext
    all_goals
      first
      | assumption
      | simp [w, Retained.partial, Model.d, Cochains.onlyCircleOne, Cochains.zero,
          c0, cu, cv, cp, cr]
    rw [← add_assoc]
    simp
  have residual := congrArg Cochains.top (square w)
  rw [image] at residual
  have residualZero : (m.d w).circleOne = zero := by
    simpa [Model.d, Cochains.onlyCircleOne, Cochains.zero] using residual
  exact ⟨w, wAbove, image.trans (congrArg _ residualZero), rfl⟩

/-- The pivots preserve existence of filtered cycles with any specified
condition on the coefficients in the all-zero local smoothing. -/
theorem Model.exists_cycle_iff (m : Model o a b p r) (g : Grades o a b p r)
    (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (filtered : ∀ {q v}, g.above q v → g.above q (m.d v))
    (q : Int) (condition : Coefficients o → Prop) :
    (∃ v, g.above q v ∧ m.d v = Cochains.zero ∧ condition v.origin) ↔
      ∃ v, g.retainedAbove q v ∧ m.toCore.cycle v ∧ condition v.origin := by
  constructor
  · rintro ⟨v, support, cycle, origin⟩
    obtain ⟨w, wAbove, wCycle, wOrigin, wX, _⟩ := m.normalize g square filtered support cycle
    have same : w.first = w.last := equal_of_add_eq_zero (by
      have eq := congrArg Cochains.circleX wCycle
      simpa [Model.d, Cochains.zero, wX] using eq)
    rcases wAbove with ⟨h0, hu, hv, _, hp, _, _, hr, _⟩
    refine ⟨⟨w.origin, w.first, w.middle, w.firstMiddle, w.middleLast⟩,
      ⟨h0, hu, hv, hp, hr⟩, ?_, wOrigin ▸ origin⟩
    exact ⟨congrArg Cochains.origin wCycle, congrArg Cochains.first wCycle,
      congrArg Cochains.middle wCycle, congrArg Cochains.firstMiddle wCycle,
      by simpa only [Model.d, Cochains.zero, same] using congrArg Cochains.middleLast wCycle⟩
  · rintro ⟨v, support, cycle, origin⟩
    obtain ⟨w, wAbove, wCycle, wOrigin⟩ := m.extend g square filtered support cycle
    exact ⟨w, wAbove, wCycle, wOrigin ▸ origin⟩

def Core.flip (c : Core o a b p r) : Core o b a r p :=
  ⟨c.dOrigin, c.dMiddle, c.dFirst, c.dMiddleLast, c.dFirstMiddle, c.originMiddle,
    c.originFirst, c.middleMiddleLast, c.firstMiddleLast, c.middleFirstMiddle,
    c.firstFirstMiddle⟩

def Grades.flip (g : Grades o a b p r) : Grades o b a r p :=
  ⟨g.origin, g.middle, g.first, g.middleLast, g.firstMiddle⟩

private def Retained.flip (v : Retained o a b p r) : Retained o b a r p :=
  ⟨v.origin, v.middle, v.first, v.middleLast, v.firstMiddle⟩

private theorem flip_retained (c : Core o a b p r) (g : Grades o a b p r)
    {q : Int} {v : Retained o a b p r}
    (support : g.retainedAbove q v) (cycle : c.cycle v) :
    g.flip.retainedAbove q v.flip ∧ c.flip.cycle v.flip := by
  obtain ⟨h0, hu, hv, hp, hr⟩ := support
  obtain ⟨c0, cu, cv, cp, cr⟩ := cycle
  refine ⟨⟨h0, hv, hu, hr, hp⟩, c0, cv, cu, ?_, ?_⟩
  · change c.dMiddleLast.map v.middleLast +ᵥ c.middleMiddleLast.map v.middle +ᵥ
      c.firstMiddleLast.map v.first = zero
    rw [add_assoc, add_comm (c.middleMiddleLast.map v.middle), ← add_assoc]
    exact cr
  · change c.dFirstMiddle.map v.firstMiddle +ᵥ c.middleFirstMiddle.map v.middle +ᵥ
      c.firstFirstMiddle.map v.first = zero
    rw [add_assoc, add_comm (c.middleFirstMiddle.map v.middle), ← add_assoc]
    exact cp

/-- Two cubes with exchanged retained matrices admit the same origin
conditions at each filtration level, irrespective of the maps into the
cancelled summands. -/
theorem Model.exists_cycle_flip_iff (left : Model o a b p r) (right : Model o b a r p)
    (g : Grades o a b p r) (same : right.toCore = left.toCore.flip)
    (leftSquare : ∀ v, left.d (left.d v) = Cochains.zero)
    (rightSquare : ∀ v, right.d (right.d v) = Cochains.zero)
    (leftFiltered : ∀ {q v}, g.above q v → g.above q (left.d v))
    (rightFiltered : ∀ {q v}, g.flip.above q v → g.flip.above q (right.d v))
    (q : Int) (condition : Coefficients o → Prop) :
    (∃ v, g.above q v ∧ left.d v = Cochains.zero ∧ condition v.origin) ↔
      ∃ v, g.flip.above q v ∧ right.d v = Cochains.zero ∧ condition v.origin := by
  rw [left.exists_cycle_iff g leftSquare leftFiltered, right.exists_cycle_iff g.flip rightSquare
    rightFiltered, same]
  constructor
  · rintro ⟨v, support, cycle, h⟩
    obtain ⟨below, closed⟩ := flip_retained _ _ support cycle
    exact ⟨v.flip, below, closed, h⟩
  · rintro ⟨v, support, cycle, h⟩
    obtain ⟨below, closed⟩ := flip_retained _ _ support cycle
    exact ⟨v.flip, below, closed, h⟩

/-- Reverse the two unit pivots on the discarded summands. -/
def Cochains.contraction (v : Cochains o a b p r) : Cochains o a b p r :=
  { Cochains.zero with last := v.circleX, circleOne := v.top }

@[simp] theorem Cochains.contraction_zero :
    (Cochains.zero : Cochains o a b p r).contraction = Cochains.zero := rfl

theorem Cochains.contraction_add (u v : Cochains o a b p r) :
    (u.add v).contraction = u.contraction.add v.contraction := rfl

theorem Cochains.contraction_above {g : Grades o a b p r} {q : Int} {v : Cochains o a b p r}
    (above : g.above q v) : g.above q v.contraction := by
  obtain ⟨_, _, _, _, _, circleX, _, _, top⟩ := above
  exact ⟨above_zero _ _, above_zero _ _, above_zero _ _, circleX, above_zero _ _, above_zero _ _,
    top, above_zero _ _, above_zero _ _⟩

/-- Take the retained rows after applying the two unit pivots. -/
def Model.project (m : Model o a b p r) (v : Cochains o a b p r) : Retained o a b p r :=
  ⟨v.origin, v.first, v.middle, v.firstMiddle, v.middleLast +ᵥ m.firstMiddleLast.map v.circleX⟩

/-- Include the surviving summands with their required circle coefficient. -/
def Model.embed (m : Model o a b p r) (v : Retained o a b p r) : Cochains o a b p r :=
  { v.partial with circleOne := (m.d v.partial).top }

@[simp] theorem Model.project_embed (m : Model o a b p r) (v : Retained o a b p r) :
    m.project (m.embed v) = v := by
  cases v
  simp [project, embed, Retained.partial]

/-- The projection followed by inclusion differs from the identity by
the boundary of the explicit contraction. -/
theorem Model.embed_project (m : Model o a b p r) (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (v : Cochains o a b p r) :
    m.embed (m.project v) = v.add ((m.d v.contraction).add (m.d v).contraction) := by
  have localRelation := congrArg Cochains.top (square (.onlyLast v.circleX))
  simp only [d, Cochains.onlyLast, Cochains.zero, Linear.map_zero, add_zero, zero_add] at localRelation
  have relation : m.middleLastTop.map (m.firstMiddleLast.map v.circleX) =
      m.circleXTop.map v.circleX +ᵥ m.lastCircleOne.map v.circleX := by
    apply equal_of_add_eq_zero
    rw [add_comm]
    exact localRelation
  apply Cochains.ext
  all_goals
    simp only [embed, project, Retained.partial, Cochains.add, Cochains.contraction, Cochains.zero,
      d, Linear.map_zero, Linear.map_add, add_zero, zero_add]
  · have equal : (v.last +ᵥ v.last) +ᵥ (m.dFirst.map v.circleX +ᵥ m.dFirst.map v.circleX) +ᵥ v.first =
        v.last +ᵥ (m.dFirst.map v.circleX +ᵥ (m.dFirst.map v.circleX +ᵥ v.first +ᵥ v.last)) := by
      ac_rfl
    simpa only [add_self, zero_add] using equal
  · rw [add_self]
  · rw [relation]
    let c := m.dFirst.map v.top
    let z := m.firstMiddleTop.map v.firstMiddle +ᵥ
      (m.middleLastTop.map v.middleLast +ᵥ (m.circleXTop.map v.circleX +ᵥ m.lastCircleOne.map v.circleX))
    have equal : (v.circleOne +ᵥ v.circleOne) +ᵥ (c +ᵥ c) +ᵥ z =
        v.circleOne +ᵥ ((c +ᵥ m.lastCircleOne.map v.circleX) +ᵥ
          (c +ᵥ m.firstMiddleTop.map v.firstMiddle +ᵥ m.circleXTop.map v.circleX +ᵥ
            v.circleOne +ᵥ m.middleLastTop.map v.middleLast)) := by
      dsimp only [c, z]
      ac_rfl
    simpa only [add_self, zero_add, z, c] using equal
  · rw [add_self]

theorem Model.embed_project_chain (m : Model o a b p r) (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (v : Cochains o a b p r) :
    m.d (m.embed (m.project v)) = m.embed (m.project (m.d v)) := by
  rw [m.embed_project square, m.embed_project square, m.d_add, m.d_add, square, square]
  apply Cochains.ext <;> simp [Cochains.add, Cochains.contraction, Cochains.zero]

/-- The differential on the five surviving summands. -/
def Core.d (c : Core o a b p r) (v : Retained o a b p r) : Retained o a b p r :=
  ⟨c.dOrigin.map v.origin, c.dFirst.map v.first +ᵥ c.originFirst.map v.origin,
    c.dMiddle.map v.middle +ᵥ c.originMiddle.map v.origin,
    c.dFirstMiddle.map v.firstMiddle +ᵥ c.firstFirstMiddle.map v.first +ᵥ c.middleFirstMiddle.map v.middle,
    c.dMiddleLast.map v.middleLast +ᵥ c.firstMiddleLast.map v.first +ᵥ c.middleMiddleLast.map v.middle⟩

private theorem Model.project_d_embed (m : Model o a b p r) (v : Retained o a b p r) :
    m.project (m.d (m.embed v)) = m.toCore.d v := by
  simp [project, embed, Model.d, Core.d, Retained.partial]

theorem Model.project_chain (m : Model o a b p r) (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (v : Cochains o a b p r) : m.project (m.d v) = m.toCore.d (m.project v) := by
  have same := congrArg m.project (m.embed_project_chain square v)
  simpa only [m.project_embed, m.project_d_embed] using same.symm

theorem Model.embed_chain (m : Model o a b p r) (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (v : Retained o a b p r) : m.d (m.embed v) = m.embed (m.toCore.d v) := by
  have same := m.embed_project_chain square (m.embed v)
  simpa only [m.project_embed, m.project_d_embed] using same

theorem Model.embed_above (m : Model o a b p r) (g : Grades o a b p r)
    (filtered : ∀ {q v}, g.above q v → g.above q (m.d v))
    {q : Int} {v : Retained o a b p r} (support : g.retainedAbove q v) : g.above q (m.embed v) := by
  obtain ⟨h0, hu, hv, hp, hr⟩ := support
  have above : g.above q v.partial :=
    ⟨h0, hu, hv, hu, hp, above_zero _ _, above_zero _ _, hr, above_zero _ _⟩
  exact ⟨h0, hu, hv, hu, hp, above_zero _ _, (filtered above).2.2.2.2.2.2.2.2, hr, above_zero _ _⟩

theorem Model.project_above (m : Model o a b p r) (g : Grades o a b p r)
    (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (filtered : ∀ {q v}, g.above q v → g.above q (m.d v))
    {q : Int} {v : Cochains o a b p r} (support : g.above q v) : g.retainedAbove q (m.project v) := by
  have normalized : g.above q (m.embed (m.project v)) := by
    rw [m.embed_project square]
    exact Grades.add_above support
      (Grades.add_above (filtered (Cochains.contraction_above support)) (Cochains.contraction_above (filtered support)))
  obtain ⟨h0, hu, hv, _, hp, _, _, hr, _⟩ := normalized
  exact ⟨h0, hu, hv, hp, hr⟩

/-- Match two monomial models through the exchanged retained summands. -/
def Model.compare (left : Model o a b p r) (right : Model o b a r p)
    (v : Cochains o a b p r) : Cochains o b a r p :=
  right.embed (left.project v).flip

theorem Model.compare_zero (left : Model o a b p r) (right : Model o b a r p) :
    left.compare right Cochains.zero = Cochains.zero := by
  apply Cochains.ext
  all_goals simp [compare, embed, project, Retained.flip, Retained.partial, d, Cochains.zero]

theorem Model.compare_add (left : Model o a b p r) (right : Model o b a r p)
    (u v : Cochains o a b p r) :
    left.compare right (u.add v) = (left.compare right u).add (left.compare right v) := by
  apply Cochains.ext
  all_goals
    simp only [compare, embed, project, Retained.flip, Retained.partial, d, Cochains.add, Linear.map_add,
      Linear.map_zero, add_zero, zero_add]
  all_goals ac_rfl

theorem Model.compare_chain (left : Model o a b p r) (right : Model o b a r p)
    (same : right.toCore = left.toCore.flip)
    (leftSquare : ∀ v, left.d (left.d v) = Cochains.zero)
    (rightSquare : ∀ v, right.d (right.d v) = Cochains.zero)
    (v : Cochains o a b p r) :
    left.compare right (left.d v) = right.d (left.compare right v) := by
  rw [compare, compare, left.project_chain leftSquare, right.embed_chain rightSquare]
  apply congrArg right.embed
  rw [same]
  cases left.project v
  simp [Core.d, Core.flip, Retained.flip, add_assoc, add_comm]
  constructor <;> ac_rfl

theorem Model.compare_inverse (left : Model o a b p r) (right : Model o b a r p)
    (leftSquare : ∀ v, left.d (left.d v) = Cochains.zero) (v : Cochains o a b p r) :
    right.compare left (left.compare right v) =
      v.add ((left.d v.contraction).add (left.d v).contraction) := by
  rw [compare, compare, right.project_embed, ← left.embed_project leftSquare]
  rfl

theorem Model.compare_above (left : Model o a b p r) (right : Model o b a r p) (g : Grades o a b p r)
    (leftSquare : ∀ v, left.d (left.d v) = Cochains.zero)
    (leftFiltered : ∀ {q v}, g.above q v → g.above q (left.d v))
    (rightFiltered : ∀ {q v}, g.flip.above q v → g.flip.above q (right.d v))
    {q : Int} {v : Cochains o a b p r} (support : g.above q v) : g.flip.above q (left.compare right v) := by
  apply right.embed_above g.flip rightFiltered
  obtain ⟨h0, hu, hv, hp, hr⟩ := left.project_above g leftSquare leftFiltered support
  exact ⟨h0, hv, hu, hr, hp⟩

open Khovanov.Pivot (supportedIn)

/-- Homological support of sector cochains, using the degrees of the
retained states and the local height offsets of the discarded states. -/
def Grades.homological (g : Grades o a b p r) (h : Int) (v : Cochains o a b p r) : Prop :=
  supportedIn g.origin h v.origin ∧ supportedIn g.first h v.first ∧ supportedIn g.middle h v.middle ∧
  supportedIn g.first h v.last ∧ supportedIn g.firstMiddle h v.firstMiddle ∧
  supportedIn (fun x => g.first x + 1) h v.circleX ∧ supportedIn (fun x => g.first x + 1) h v.circleOne ∧
  supportedIn g.middleLast h v.middleLast ∧ supportedIn g.shiftedFirst h v.top

def Grades.retainedHomological (g : Grades o a b p r) (h : Int) (v : Retained o a b p r) : Prop :=
  supportedIn g.origin h v.origin ∧ supportedIn g.first h v.first ∧ supportedIn g.middle h v.middle ∧
  supportedIn g.firstMiddle h v.firstMiddle ∧ supportedIn g.middleLast h v.middleLast

private theorem Grades.homological_add {g : Grades o a b p r} {h : Int} {u v : Cochains o a b p r}
    (hu : g.homological h u) (hv : g.homological h v) : g.homological h (u.add v) := by
  obtain ⟨h0, hf, hm, hl, hp, hx, hc, hr, ht⟩ := hu
  obtain ⟨k0, kf, km, kl, kp, kx, kc, kr, kt⟩ := hv
  exact ⟨h0.add k0, hf.add kf, hm.add km, hl.add kl, hp.add kp, hx.add kx, hc.add kc, hr.add kr, ht.add kt⟩

private theorem supported_zero (grade : Type) (f : grade → Int) (h : Int) :
    supportedIn f h zero := fun _ _ => rfl

theorem Cochains.contraction_homological {g : Grades o a b p r} {h : Int} {v : Cochains o a b p r}
    (support : g.homological h v) : g.homological (h - 1) v.contraction := by
  obtain ⟨_, _, _, _, _, hx, _, _, ht⟩ := support
  refine ⟨supported_zero _ _ _, supported_zero _ _ _, supported_zero _ _ _, ?_, supported_zero _ _ _,
    supported_zero _ _ _, ?_, supported_zero _ _ _, supported_zero _ _ _⟩
  · intro x outside
    exact hx x (fun equal => outside (by change g.first x + 1 = h at equal; omega))
  · intro x outside
    change g.first x + 1 ≠ h - 1 at outside
    exact ht x (fun equal => outside (by unfold Grades.shiftedFirst at equal; omega))

theorem Model.embed_homological (m : Model o a b p r) (g : Grades o a b p r)
    (raises : ∀ {h v}, g.homological h v → g.homological (h + 1) (m.d v))
    {h : Int} {v : Retained o a b p r} (support : g.retainedHomological h v) :
    g.homological h (m.embed v) := by
  obtain ⟨h0, hf, hm, hp, hr⟩ := support
  have partialSupport : g.homological h v.partial :=
    ⟨h0, hf, hm, hf, hp, supported_zero _ _ _, supported_zero _ _ _, hr, supported_zero _ _ _⟩
  have top := (raises partialSupport).2.2.2.2.2.2.2.2
  refine ⟨h0, hf, hm, hf, hp, supported_zero _ _ _, ?_, hr, supported_zero _ _ _⟩
  intro x outside
  change g.first x + 1 ≠ h at outside
  exact top x (fun equal => outside (by unfold Grades.shiftedFirst at equal; omega))

theorem Model.project_homological (m : Model o a b p r) (g : Grades o a b p r)
    (square : ∀ v, m.d (m.d v) = Cochains.zero)
    (raises : ∀ {h v}, g.homological h v → g.homological (h + 1) (m.d v))
    {h : Int} {v : Cochains o a b p r} (support : g.homological h v) :
    g.retainedHomological h (m.project v) := by
  have normalized : g.homological h (m.embed (m.project v)) := by
    rw [m.embed_project square]
    have dh := raises (Cochains.contraction_homological support)
    have hd := Cochains.contraction_homological (raises support)
    rw [Int.sub_add_cancel] at dh
    rw [Int.add_sub_cancel] at hd
    exact Grades.homological_add support (Grades.homological_add dh hd)
  obtain ⟨h0, hf, hm, _, hp, _, _, hr, _⟩ := normalized
  exact ⟨h0, hf, hm, hp, hr⟩

theorem Model.compare_homological (left : Model o a b p r) (right : Model o b a r p)
    (g : Grades o a b p r) (leftSquare : ∀ v, left.d (left.d v) = Cochains.zero)
    (leftRaises : ∀ {h v}, g.homological h v → g.homological (h + 1) (left.d v))
    (rightRaises : ∀ {h v}, g.flip.homological h v → g.flip.homological (h + 1) (right.d v))
    {h : Int} {v : Cochains o a b p r} (support : g.homological h v) :
    g.flip.homological h (left.compare right v) := by
  apply right.embed_homological g.flip rightRaises
  obtain ⟨h0, hf, hm, hp, hr⟩ := left.project_homological g leftSquare leftRaises support
  exact ⟨h0, hm, hf, hr, hp⟩

end Jones.BarNatan.ReidemeisterThree
