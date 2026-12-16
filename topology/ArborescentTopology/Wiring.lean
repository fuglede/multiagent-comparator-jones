import ArborescentTopology.StateSum

/-!
# Endpoint wiring and the bracket modulo two
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

/-- The three endpoint matchings. The fourth value records at least one
closed component in the ball, in which case we need no endpoint data. -/
inductive Wiring where
  | h | v | x | ring
  deriving DecidableEq, Repr

namespace Wiring

def rotate : Wiring → Wiring
  | h => v
  | v => h
  | p => p

def join : Wiring → Wiring → Wiring
  | ring, _ | _, ring | v, v => ring
  | h, p | p, h => p
  | x, x => h
  | _, _ => v

def first : Wiring → ℤ
  | h | x => 1
  | _ => 0

def second : Wiring → ℤ
  | v | x => 1
  | _ => 0

def single (p q : Wiring) := p ≠ ring ∧ q ≠ ring ∧ p ≠ q

end Wiring

def wires : Diagram → Wiring
  | .horizontal => .h
  | .vertical => .v
  | .tile _ => .x
  | .turn d => d.wires.rotate
  | .translate _ d => d.wires
  | .sum d e => d.wires.join e.wires

def SingleCycle (d e : Diagram) := d.wires.single e.wires

/-- At A=1 with the sign retained until reduction modulo two. -/
def total (p : Poly) := weight p (fun _ => 1)

theorem total_add (p q : Poly) : total (p ++ q) = total p + total q := weight_add ..

theorem total_product (p q : Poly) : total (product p q) = total p * total q := by
  unfold total
  rw [weight_product]
  induction p with
  | nil => simp [weight]
  | cons h t i =>
    obtain ⟨a, k⟩ := h
    simp only [weight, i]
    ring

def Records (p : Pairing) (t : Wiring) :=
  total p.1 % 2 = t.first ∧ total p.2 % 2 = t.second

theorem Records.compose {p q : Pairing} {i j : Wiring} (a : Records p i) (b : Records q j) :
    Records (Laurent.compose p q) (i.join j) := by
  have E : total Laurent.loop = -2 := rfl
  simp only [Records, Laurent.compose, total_product, total_add, E]
  rw [Int.mul_emod, a.1, b.1, show ∀ u v : ℤ, (u + -2*v)%2 = u%2 by intros; omega,
    Int.add_emod, Int.mul_emod (total p.1) (total q.2),
    Int.mul_emod (total p.2) (total q.1), a.1, a.2, b.1, b.2]
  cases i <;> cases j <;> decide

theorem records (d : Diagram) : Records (bracket d.raw) d.wires := by
  induction d with
  | horizontal | vertical => exact ⟨rfl, rfl⟩
  | tile inv => cases inv <;> exact ⟨rfl, rfl⟩
  | translate _ _ i => exact i
  | turn d i =>
    change total (bracket d.raw).2 % 2 = d.wires.rotate.first ∧
      total (bracket d.raw).1 % 2 = d.wires.rotate.second
    rw [i.1, i.2]
    cases d.wires <;> decide
  | sum _ _ i j => exact i.compose j

theorem odd_iff (d e : Diagram) : total (closed d.raw e.raw) % 2 = 1 ↔ SingleCycle d e := by
  have E : total Laurent.loop = -2 := rfl
  have c := (records d).compose (records e)
  rw [closed, numerator, total_add, total_product, E]
  rw [show ∀ a b : ℤ, (a + -2*b)%2 = a%2 by intros; omega, c.2]
  unfold SingleCycle Wiring.single
  cases d.wires <;> cases e.wires <;> decide

theorem substitute_mod (v : Poly) : total (substitute v) % 2 = value v % 2 := by
  unfold total value
  induction v with
  | nil => rfl
  | cons h t i =>
    obtain ⟨a, k⟩ := h
    rw [substitute, weight, weight]
    unfold parity at *
    split <;> simp only [Int.mul_one, Int.mul_neg] <;> omega

theorem single_of_represents {d e : Diagram} {w : ℤ} {v : Poly}
    (h : Represents d.raw e.raw w v) (u : V.UnitVal (value v)) : SingleCycle d e := by
  apply (odd_iff d e).mp
  have a : total (jones d.raw e.raw w) = total (substitute v) := ext_weight h _
  have b := substitute_mod v
  rw [← a, total, jones, weight_times] at b
  change ((if w % 2 = 0 then 1 else -1) * total (closed d.raw e.raw)) % 2 = _ at b
  unfold V.UnitVal at u
  split at b <;> simp only [one_mul, neg_one_mul] at b <;> omega

end Jones.Arborescent.Pillow.Geometry.Diagram
