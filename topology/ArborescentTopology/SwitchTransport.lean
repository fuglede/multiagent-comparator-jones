import ArborescentTopology.LocalKnotRatio

/-!
# Comparison by moving a singular diagram and resolving further crossings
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

variable {D E : PairData}

def Together (D E : PairData) := Move D.both E.both ∧ ∀ i, Move (D.part i) (E.part i)

theorem Together.near (h : Together D E) : Near D.ratio E.ratio := by
  apply Near.of_eq
  intro x t
  rw [PairData.ratio,PairData.ratio,PairData.denom,PairData.denom,
    h.1.value t,(h.2 false).value t,(h.2 true).value t]

def Elementary (D E : PairData) := Together D E ∨ Local D E

inductive LocalChange : PairData → PairData → Prop
  | basic {D E : PairData} : Elementary D E → LocalChange D E
  | symm {D E : PairData} : LocalChange D E → LocalChange E D
  | trans {D E F : PairData} : LocalChange D E → LocalChange E F → LocalChange D F

theorem LocalChange.refl (D : PairData) : LocalChange D D :=
  .basic (.inl ⟨.refl _,fun _ => .refl _⟩)

theorem LocalChange.stable (h : LocalChange D E) (n) :
    Van n (fun x => D.ratio x - E.ratio x) := by
  induction h with
  | basic p =>
    rcases p with p|p
    · exact p.near.difference n
    exact p.ratio.difference n
  | symm _ ih => exact ih.neg.congr (by intro _ _;ring)
  | trans _ _ i j => exact (i.add j).congr (by intro _ _;ring)

def halves (F G : Family) : Family
  | [] => F []
  | true::l => F l
  | false::l => G l

def difference (k : ℕ) (D : Family) := alternate k (fun l => (D l).ratio)

theorem halves_difference (k : ℕ) (F G : Family) :
    difference (k+1) (halves F G) = fun x => difference k F x - difference k G x :=
  alternate_sub k (fun l => (F l).ratio) (fun l => (G l).ratio)

/-- Compare two cubes with k unresolved intersections. A further crossing
can be carried along the same comparison by keeping both resolutions.
On reaching n intersections the alternating difference is divisible by
the required power. -/
inductive Compare (n : ℕ) : ℕ → Family → Family → Prop
  | localChange {k : ℕ} {F G : Family} :
      (∀ l : List Bool, l.length = k → LocalChange (F l) (G l)) → Compare n k F G
  | enough {k : ℕ} {F G : Family} : n ≤ k+1 → Switches (k+1) (halves F G) → Compare n k F G
  | carry {k : ℕ} {F G U V : Family} :
      Compare n (k+1) (halves F G) (halves U V) → Compare n k U V → Compare n k F G
  | symm {k : ℕ} {F G : Family} : Compare n k F G → Compare n k G F
  | trans {k : ℕ} {F G H : Family} : Compare n k F G → Compare n k G H → Compare n k F H

theorem Compare.bound {F G : Family} (h : Compare n k F G) :
    Van n (fun x => difference k F x - difference k G x) := by
  induction h with
  | @localChange k F G p =>
    rw [← halves_difference,difference,alternate]
    exact alternate_bound (fun l t => (p l t).stable n)
  | enough w p =>
    rw [← halves_difference]
    exact p.alternating.mono w
  | carry _ _ i j =>
    rw [halves_difference,halves_difference] at i
    exact (i.add j).congr (by intro _ _;ring)
  | symm _ ih => exact ih.neg.congr (by intro _ _;ring)
  | trans _ _ i j => exact (i.add j).congr (by intro _ _;ring)

def Connects (n : ℕ) (D E : PairData) := Compare n 0 (fun _ => D) (fun _ => E)

theorem Connects.ratio (p : Connects n D E) :
    Ratio n D.both.value E.both.value D.denom E.denom :=
  (D.separate E).mp (Compare.bound p)

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
