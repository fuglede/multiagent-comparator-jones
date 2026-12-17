import ArborescentTopology.SwitchCubes

/-!
# Alternating differences of the two-component quotient
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

variable {u v w : ℝ → ℝ} {k r : ℕ}

variable {F G H : List Bool → ℝ → ℝ}

/-- The order of the differences also applies to the quotient by
the two separate knot values. -/
structure PairData where
  both : Network
  part : Bool → Network
  knot : ∀ i, (part i).value 1 = 2

def PairData.denom (D : PairData) (x : ℝ) :=
  (D.part false).value x * (D.part true).value x

def PairData.ratio (D : PairData) (x : ℝ) := D.both.value x / D.denom x

theorem PairData.laurent (D : PairData) : Laurent D.denom :=
  (D.part false).laurent.mul (D.part true).laurent

theorem PairData.unit (D : PairData) : D.denom 1 ≠ 0 := by
  rw [denom,D.knot,D.knot]
  norm_num

def Family := List Bool → PairData

def Switches (k : ℕ) (D : Family) :=
  ReadsCube k (fun l => (D l).both) ∧ ∀ i, ReadsCube k (fun l => (D l).part i)

theorem Switches.ratio {D : Family} (p : Switches k D) :
    Filtered 0 k (fun l => (D l).ratio) :=
  p.1.filtered.div ((p.2 false).filtered.mul (p.2 true).filtered) (fun l _ => (D l).unit)

def alternate : ℕ → Cube → ℝ → ℝ
  | 0,F => F []
  | k+1,F => alternate k (change F)

theorem Filtered.bound (h : Filtered r k F) : Van (r+k) (alternate k F) := by
  induction k generalizing r F with
  | zero => exact h
  | succ k ih =>
    rw [show r+(k+1) = r+1+k by omega]
    exact ih h.next

theorem Switches.alternating {D : Family} (p : Switches k D) :
    Van k (alternate k (fun l => (D l).ratio)) := by
  simpa only [zero_add] using p.ratio.bound

theorem alternate_sub (k : ℕ) (F G : Cube) :
    alternate k (fun l x => F l x - G l x) = fun x => alternate k F x - alternate k G x := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    have e : change (fun l x => F l x - G l x) = fun l x => change F l x - change G l x := by
      funext l x;unfold change;ring
    rw [alternate,e,ih]
    rfl

theorem alternate_bound (h : ∀ l : List Bool, l.length = k → Van n (F l)) :
    Van n (alternate k F) := by
  induction k generalizing F with
  | zero => exact h [] rfl
  | succ k ih =>
    apply ih (F := change F)
    intro l t
    exact (h (true::l) (by simp [t])).sub (h (false::l) (by simp [t]))

theorem PairData.separate (D E : PairData) :
    Van n (fun x => D.ratio x - E.ratio x) ↔ Ratio n D.both.value E.both.value D.denom E.denom :=
  Van.ratio D.both.laurent E.both.laurent D.laurent E.laurent D.unit E.unit

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
