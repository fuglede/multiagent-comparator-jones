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

private def Cochains.add (v w : Cochains o a b p r) : Cochains o a b p r :=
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

end Jones.BarNatan.ReidemeisterThree
