import Proofs.JonesPartialTwoTrees

/-!
# Forest neighborhoods in the graph on pairs

Local arithmetic for notes/jones-forest-neighborhoods.md.
The incidence counts and the decomposition of induced paths
are the graph-theoretic inputs.
-/

namespace Jones.ForestNeighborhoods

theorem ranks (n m t p c a b : Int) (forest : c = 2*m-3*t)
    (first : a = c-n-p+1) (second : b = 3*t-m-t+p) :
    a+b = m-n+1-t := by omega

theorem alternatives (a b : Int) (A : 0 ≤ a) (B : 0 ≤ b) (cost : a+b ≤ 1) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega

/-- Only one diamond has to retain the exact number of marks. -/
theorem diamond (t q p w R D : Int) (ts : 2 ≤ t) (ds : 1 ≤ q) (marks : w ≤ p)
    (small : p ≤ 1 → D ≤ R-18*t-66*q)
    (large : 2 ≤ p → D ≤ R-6*t-12*p-30*q-12*(4-w)) :
    D ≤ R-48-6*t-30*q := by omega

/-- Twice the Fibonacci number of index d+1. -/
def cap : Nat → Nat
  | 0 => 2
  | 1 => 2
  | d+2 => cap (d+1) + cap d

/-- A state is a pair of terminals in a 2-tree. The split removes
one edge from paths using the older neighbor and two from the rest. -/
theorem paths {α : Type} (P : α → Nat → Nat) (far : α → Nat → Prop)
    (zero : ∀ x, far x 0 → 2*P x 0+P x 1 ≤ 2)
    (one : ∀ x, far x 1 → 2*P x 1+P x 2 ≤ 2)
    (split : ∀ x d, far x (d+2) → ∃ u v, far u (d+1) ∧ far v d ∧
        ∀ j, P x (j+2) ≤ P u (j+1) + P v j)
    (d : Nat) : ∀ x, far x d → 2*P x d+P x (d+1) ≤ cap d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x h
    match d with
    | 0 => exact zero x h
    | 1 => exact one x h
    | d+2 =>
      obtain ⟨u, v, hu, hv, bound⟩ := split x d h
      have := ih (d+1) (by omega) u hu
      have := ih d (by omega) v hv
      have := bound d
      have := bound (d+1)
      have : P x (d+1+2) = P x (d+2+1) := rfl
      rw [cap]
      omega

theorem caps : cap 2 = 4 ∧ cap 3 = 6 ∧ cap 4 = 10 ∧ cap 5 = 16 := by decide

theorem chainSize (d k : Int) (walk : d ≤ 1+k/2) : 2*d-2 ≤ k := by omega

theorem chain (k t q f : Int) (ts : k ≤ t) (ds : k-1 ≤ q) (fs : k-2 ≤ f) :
    54*k-66 ≤ 6*t+30*q+18*f := by omega

theorem oneChain (d k s : Int) (size : 2*d-2 ≤ k)
    (cases : (d = 3 ∧ s ≤ 6) ∨ (d = 4 ∧ s ≤ 10) ∨ (d = 5 ∧ s ≤ 8)) :
    30*s < 48+54*k-66 := by omega

theorem strips (k s : Int) (size : 7 ≤ k) (paths : s ≤ 10+4) :
    30*s < 48+54*k := by omega

theorem twoChains (a b c d g : Nat)
    (left : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b ≤ 1))
    (right : (c = 2 ∧ d = 0) ∨ (c = 1 ∧ d ≤ 1))
    (three : a+c = 3 → 1 ≤ g) (four : a+c = 4 → 4 ≤ g) :
    30*(2*a*c+a*d+b*c) < 48+42+42+96*g := by
  rcases left with ⟨rfl,rfl⟩ | ⟨rfl,hb⟩ <;>
    rcases right with ⟨rfl,rfl⟩ | ⟨rfl,hd⟩ <;> omega

end Jones.ForestNeighborhoods
