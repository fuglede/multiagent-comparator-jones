import Proofs.ConwayFamilyJets

/-!
Compute the support of a Laurent polynomial from its convolution
action. At each end allow an arbitrary nonzero coefficient, and test
for strict separation when adding two polynomials.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

open Moves
abbrev Op := Test → Test
structure Ends (p : Op) (l r : Int) : Prop where
  vanish : ∀ f n, (∀ i, l ≤ i → i ≤ r → f (n+i) = 0) → p f n = 0
  low : ∀ f n, (∀ i, l < i → i ≤ r → f (n+i) = 0) → f (n+l) ≠ 0 → p f n ≠ 0
  high : ∀ f n, (∀ i, l ≤ i → i < r → f (n+i) = 0) → f (n+r) ≠ 0 → p f n ≠ 0

def plus (p q : Op) : Op := fun f n => p f n + q f n

variable {p q : Op} {l r u v : Int}
theorem Ends.ordered (a : Ends p l r) : l ≤ r := by
  by_cases e : l ≤ r
  · exact e
  have t := a.low (fun _ => 1) 0 (by intros; omega) (by decide)
  exact (t (a.vanish _ _ (by intros; omega))).elim

theorem Ends.prod (a : Ends p l r) (b : Ends q u v) : Ends (p ∘ q) (l+u) (r+v) := by
  have := a.ordered
  constructor
  · intro f n h
    apply a.vanish
    intro i g k
    apply b.vanish
    intro j y z
    rw [Int.add_assoc]; exact h _ (by omega) (by omega)
  · intro f n h w
    apply a.low
    · intro i g k
      apply b.vanish
      intro j y z
      rw [Int.add_assoc]; exact h _ (by omega) (by omega)
    apply b.low
    · intro j y z
      rw [Int.add_assoc]; exact h _ (by omega) (by omega)
    rwa [Int.add_assoc]
  · intro f n h w
    apply a.high
    · intro i g k
      apply b.vanish
      intro j y z
      rw [Int.add_assoc]; exact h _ (by omega) (by omega)
    apply b.high
    · intro j y z
      rw [Int.add_assoc]; exact h _ (by omega) (by omega)
    rwa [Int.add_assoc]

theorem Ends.extend (a : Ends p l r) (b : Ends q u v) (i : l < u) (j : r < v) :
    Ends (plus p q) l v := by
  unfold plus
  constructor
  · intro f n h
    rw [a.vanish f n (fun k g t => h k g (by omega)),
        b.vanish f n (fun k g t => h k (by omega) t)]; rfl
  · intro f n h w
    rw [b.vanish f n (fun k g t => h k (by omega) t),Int.add_zero]
    exact a.low f n (fun k g t => h k g (by omega)) w
  · intro f n h w
    rw [a.vanish f n (fun k g t => h k g (by omega)),Int.zero_add]
    exact b.high f n (fun k g t => h k (by omega) t) w

theorem Ends.inside (a : Ends p l r) (b : Ends q u v) (i : l < u) (j : v < r) :
    Ends (plus p q) l r := by
  unfold plus
  constructor
  · intro f n h
    rw [a.vanish f n h,b.vanish f n (fun k g t => h k (by omega) (by omega))]; rfl
  · intro f n h w
    rw [b.vanish f n (fun k g t => h k (by omega) (by omega)),Int.add_zero]
    exact a.low f n h w
  · intro f n h w
    rw [b.vanish f n (fun k g t => h k (by omega) (by omega)),Int.add_zero]
    exact a.high f n h w

theorem plus_symm (p q : Op) : plus p q = plus q p := by
  funext f n; exact Int.add_comm _ _

theorem Ends.coeff {p : Poly} (h : Ends (act p) l r) :
    Laurent.coeff p l ≠ 0 ∧ Laurent.coeff p r ≠ 0 ∧
    ∀ k, Laurent.coeff p k ≠ 0 → l ≤ k ∧ k ≤ r := by
  let f (k i : Int) := if i = k then (1:Int) else 0
  have eq (k : Int) : act p (f k) 0 = Laurent.coeff p k := by simp [act,f,Laurent.coeff]
  constructor
  · rw [← eq]; apply h.low <;> unfold f <;> intros <;> split <;> omega
  constructor
  · rw [← eq]; apply h.high <;> unfold f <;> intros <;> split <;> omega
  intro k t
  by_cases g : l ≤ k ∧ k ≤ r
  · exact g
  rw [← eq] at t
  exact False.elim (t (h.vanish _ _ (by unfold f; intros; split <;> omega)))

theorem loop_end : Ends (act loop) (-2) 2 := by
  constructor
  · intro f n h
    rw [loop_act,h 2 (by decide) (by decide),show n-2=n+(-2) by omega,h (-2) (by decide) (by decide)]
    decide
  · intro f n h w
    rw [loop_act,h 2 (by decide) (by decide)]
    rw [show n-2=n+(-2) by omega]; omega
  · intro f n h w
    rw [loop_act,show n-2=n+(-2) by omega,h (-2) (by decide) (by decide)]; omega

theorem atom_end (k : Int) : Ends (fun f n => -f (n+k)) k k := by
  constructor
  · intro f n h; rw [h k (by omega) (by omega)]; decide
  · intro f n _ h; omega
  · intro f n _ h; omega

end FamilyPoly
end Jones.Arborescent.Raw
