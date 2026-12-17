import ArborescentTopology.RationalOrders

/-!
# Finite differences of products and reciprocal functions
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

abbrev Cube := List Bool → ℝ → ℝ

def face (F : Cube) (b : Bool) : Cube := fun l => F (b::l)

def change (F : Cube) : Cube := fun l x => F (true::l) x - F (false::l) x

/-- On every face, each new difference increases the guaranteed order by one. -/
def Filtered (r : ℕ) : ℕ → Cube → Prop
  | 0, F => Van r (F [])
  | k+1, F => (∀ b, Filtered r k (face F b)) ∧ Filtered (r+1) k (change F)

theorem Filtered.at (p : Filtered r (k+1) F) (b) : Filtered r k (face F b) := p.1 b

theorem Filtered.next (p : Filtered r (k+1) F) : Filtered (r+1) k (change F) := p.2

theorem Filtered.vertex (p : Filtered r k F) {l : List Bool} (h : l.length = k) : Van r (F l) := by
  induction l generalizing F k with
  | nil => subst k;exact p
  | cons b l ih =>
    subst k
    exact ih (p.at b) rfl

theorem Filtered.sub (p : Filtered r k F) (q : Filtered r k G) :
    Filtered r k (fun l x => F l x - G l x) := by
  induction k generalizing F G r with
  | zero => exact Van.sub p q
  | succ k ih =>
    refine ⟨fun b => ih (p.at b) (q.at b),?_⟩
    have e : change (fun l x => F l x - G l x) = fun l x => change F l x - change G l x := by
      funext l x;unfold change;ring
    rw [e]
    exact ih p.next q.next

theorem Filtered.zero (r k : ℕ) : Filtered r k (fun _ _ => 0) := by
  induction k generalizing r with
  | zero => exact Van.zero r
  | succ k ih =>
    refine ⟨fun _ => ih _,?_⟩
    have e : change (fun _ _ => 0) = fun _ _ => 0 := by funext l x;simp [change]
    rw [e]
    exact ih _

theorem Filtered.const (p : Van r f) (k) : Filtered r k (fun _ => f) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    refine ⟨fun _ => ih,?_⟩
    have e : change (fun _ => f) = fun _ _ => 0 := by funext l x;simp [change]
    rw [e]
    exact .zero _ _

theorem Filtered.neg (p : Filtered r k F) : Filtered r k (fun l x => -F l x) := by
  simpa only [zero_sub] using (Filtered.zero r k).sub p

theorem Filtered.add (p : Filtered r k F) (q : Filtered r k G) :
    Filtered r k (fun l x => F l x + G l x) := by
  simpa only [sub_neg_eq_add] using p.sub q.neg

theorem Filtered.mul (p : Filtered r k F) (q : Filtered n k G) :
    Filtered (r+n) k (fun l x => F l x * G l x) := by
  induction k generalizing F G r n with
  | zero => exact Van.mul p q
  | succ k ih =>
    refine ⟨fun b => ih (p.at b) (q.at b),?_⟩
    have e : change (fun l x => F l x * G l x) =
        fun l x => change F l x * face G false l x + face F true l x * change G l x := by
      funext l x;unfold change face;ring
    rw [e]
    apply Filtered.add
    · rw [show r+n+1 = r+1+n by omega]
      exact ih p.next (q.at _)
    exact ih (p.at true) q.next (r := r) (n := n+1)

def Near (f g : ℝ → ℝ) :=
  ∃ d, Van 0 d ∧ d 1 ≠ 0 ∧ ∀ x : ℝ, x ≠ 0 → d x ≠ 0 → g x = f x

theorem Near.sub (p : Near f g) (q : Near u v) :
    Near (fun x => f x - u x) (fun x => g x - v x) := by
  obtain ⟨d,a,k,w⟩ := p
  obtain ⟨e,b,t,l⟩ := q
  exact ⟨_,a.mul b,mul_ne_zero k t,fun x h m =>
    congrArg₂ (· - ·) (w x h (left_ne_zero_of_mul m)) (l x h (right_ne_zero_of_mul m))⟩

theorem Filtered.congr (p : Filtered r k F) (t : ∀ l : List Bool, l.length = k → Near (F l) (G l)) :
    Filtered r k G := by
  induction k generalizing F G r with
  | zero =>
    obtain ⟨_,a,b,u⟩ := t [] rfl
    exact Van.off p a b u
  | succ k ih =>
    refine ⟨fun b => ih (p.at b) (fun l u => t (b::l) (by simp [u])),?_⟩
    exact ih p.next fun l u => (t (true::l) (by simp [u])).sub (t (false::l) (by simp [u]))

theorem Filtered.inv (p : Filtered 0 k F) (t : ∀ l : List Bool, l.length = k → F l 1 ≠ 0) :
    Filtered 0 k (fun l x => (F l x)⁻¹) := by
  induction k generalizing F with
  | zero => exact Van.inv p (t [] rfl)
  | succ k ih =>
    have u (b) := ih (p.at b) (fun l h => t (b::l) (by simp [h]))
    refine ⟨u,(((p.next.mul (u true)).mul (u false)).neg).congr ?_⟩
    intro l h
    have j (b : Bool) : (b::l).length = k+1 := by simp [h]
    refine ⟨_,(p.vertex (j true)).mul (p.vertex (j false)),mul_ne_zero
      (t _ (j true)) (t _ (j false)),?_⟩
    intro x _ v
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp v
    unfold change face
    field_simp
    ring

theorem Filtered.div (p : Filtered r k F) (q : Filtered 0 k G)
    (t : ∀ l : List Bool, l.length = k → G l 1 ≠ 0) :
    Filtered r k (fun l x => F l x / G l x) := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using p.mul (q.inv t)

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
