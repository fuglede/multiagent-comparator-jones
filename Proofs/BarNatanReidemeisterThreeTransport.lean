import Proofs.BarNatanReidemeisterThreeReduction

/-! Independent changes of basis on the five ordinary label types. -/

namespace Jones.BarNatan.ReidemeisterThree

open Khovanov.Pivot (add)

variable {o a b p r O A B P R : Type}

/-- An invertible linear change of coordinates on the coefficient vectors. -/
@[ext] structure LinearEquiv (s t : Type) where
  forward : Linear s t
  backward : Linear t s
  forward_backward : ∀ v, forward.map (backward.map v) = v
  backward_forward : ∀ v, backward.map (forward.map v) = v

attribute [simp] LinearEquiv.forward_backward LinearEquiv.backward_forward

def LinearEquiv.reverse {s t : Type} (e : LinearEquiv s t) : LinearEquiv t s :=
  ⟨e.backward, e.forward, e.backward_forward, e.forward_backward⟩

/-- Apply the first change of basis and then the second. -/
def LinearEquiv.comp {s t u : Type} (e : LinearEquiv s t) (f : LinearEquiv t u) : LinearEquiv s u where
  forward := {
    map := f.forward.map ∘ e.forward.map
    map_zero := by simp
    map_add := by simp }
  backward := {
    map := e.backward.map ∘ f.backward.map
    map_zero := by simp
    map_add := by simp }
  forward_backward v := by simp
  backward_forward v := by simp

/-- Transport a map to new coordinates on its source and target. -/
def Linear.transport {s t S T : Type} (f : Linear s t) (e : LinearEquiv s S)
    (g : LinearEquiv t T) : Linear S T where
  map v := g.forward.map (f.map (e.backward.map v))
  map_zero := by simp
  map_add u v := by simp

/-- A common coordinate change on each of the ordinary label types of the matrix. -/
@[ext] structure Chart (o a b p r O A B P R : Type) where
  origin : LinearEquiv o O
  first : LinearEquiv a A
  middle : LinearEquiv b B
  firstMiddle : LinearEquiv p P
  middleLast : LinearEquiv r R

def Chart.reverse (e : Chart o a b p r O A B P R) : Chart O A B P R o a b p r :=
  ⟨e.origin.reverse, e.first.reverse, e.middle.reverse, e.firstMiddle.reverse, e.middleLast.reverse⟩

def Chart.flip (e : Chart o a b p r O A B P R) : Chart o b a r p O B A R P :=
  ⟨e.origin, e.middle, e.first, e.middleLast, e.firstMiddle⟩

def Chart.comp {OO AA BB PP RR : Type} (e : Chart o a b p r O A B P R)
    (f : Chart O A B P R OO AA BB PP RR) : Chart o a b p r OO AA BB PP RR :=
  ⟨e.origin.comp f.origin, e.first.comp f.first, e.middle.comp f.middle,
    e.firstMiddle.comp f.firstMiddle, e.middleLast.comp f.middleLast⟩

def Chart.map (e : Chart o a b p r O A B P R) (v : Cochains o a b p r) : Cochains O A B P R :=
  ⟨e.origin.forward.map v.origin, e.first.forward.map v.first, e.middle.forward.map v.middle,
    e.first.forward.map v.last, e.firstMiddle.forward.map v.firstMiddle, e.first.forward.map v.circleX,
    e.first.forward.map v.circleOne, e.middleLast.forward.map v.middleLast, e.first.forward.map v.top⟩

@[simp] theorem Chart.map_zero (e : Chart o a b p r O A B P R) : e.map Cochains.zero = Cochains.zero := by
  apply Cochains.ext <;> simp [map, Cochains.zero]

@[simp] theorem Chart.reverse_map (e : Chart o a b p r O A B P R) (v : Cochains o a b p r) :
    e.reverse.map (e.map v) = v := by
  apply Cochains.ext <;> simp [reverse, LinearEquiv.reverse, map]

@[simp] theorem Chart.map_reverse (e : Chart o a b p r O A B P R) (v : Cochains O A B P R) :
    e.map (e.reverse.map v) = v := by
  apply Cochains.ext <;> simp [reverse, LinearEquiv.reverse, map]

def Core.transport (c : Core o a b p r) (e : Chart o a b p r O A B P R) : Core O A B P R where
  dOrigin := c.dOrigin.transport e.origin e.origin
  dFirst := c.dFirst.transport e.first e.first
  dMiddle := c.dMiddle.transport e.middle e.middle
  dFirstMiddle := c.dFirstMiddle.transport e.firstMiddle e.firstMiddle
  dMiddleLast := c.dMiddleLast.transport e.middleLast e.middleLast
  originFirst := c.originFirst.transport e.origin e.first
  originMiddle := c.originMiddle.transport e.origin e.middle
  firstFirstMiddle := c.firstFirstMiddle.transport e.first e.firstMiddle
  middleFirstMiddle := c.middleFirstMiddle.transport e.middle e.firstMiddle
  firstMiddleLast := c.firstMiddleLast.transport e.first e.middleLast
  middleMiddleLast := c.middleMiddleLast.transport e.middle e.middleLast

theorem Core.transport_comp {OO AA BB PP RR : Type} (c : Core o a b p r)
    (e : Chart o a b p r O A B P R) (f : Chart O A B P R OO AA BB PP RR) :
    (c.transport e).transport f = c.transport (e.comp f) := rfl

theorem Core.transport_flip (c : Core o a b p r) (e : Chart o a b p r O A B P R) :
    c.flip.transport e.flip = (c.transport e).flip := rfl

def Model.transport (m : Model o a b p r) (e : Chart o a b p r O A B P R) : Model O A B P R where
  toCore := m.toCore.transport e
  firstCircleOne := m.firstCircleOne.transport e.first e.first
  lastCircleOne := m.lastCircleOne.transport e.first e.first
  firstMiddleTop := m.firstMiddleTop.transport e.firstMiddle e.first
  circleXTop := m.circleXTop.transport e.first e.first
  middleLastTop := m.middleLastTop.transport e.middleLast e.first

/-- Independent basis changes on the ordinary components preserve the matrix
form, including both identity pivots. -/
theorem Model.transport_d (m : Model o a b p r) (e : Chart o a b p r O A B P R)
    (v : Cochains o a b p r) : (m.transport e).d (e.map v) = e.map (m.d v) := by
  apply Cochains.ext <;> simp [transport, Core.transport, Linear.transport, Chart.map, d]

theorem Model.transport_square (m : Model o a b p r) (e : Chart o a b p r O A B P R)
    (square : ∀ v, m.d (m.d v) = Cochains.zero) (v : Cochains O A B P R) :
    (m.transport e).d ((m.transport e).d v) = Cochains.zero := by
  have one := m.transport_d e (e.reverse.map v)
  rw [e.map_reverse] at one
  rw [one, m.transport_d, square, e.map_zero]

end Jones.BarNatan.ReidemeisterThree
