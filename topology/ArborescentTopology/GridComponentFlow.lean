import ArborescentTopology.GridPropagation

/-!
# One known crossing or one free name determines a whole component
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

variable {A B R : List (Index N)}

variable {s : Bool} {v : 1 < N} {f t : Index N → Prop}

variable {g : Socket N → Prop} {u : Socket N}

theorem Flow.second (d : Flow P S u A R g) (v : 1 < N) (p : Generic P) (a : k.1 ∈ S)
    (w : Flag P g k) : g (legPort P k true k true) :=
  (d.joins k a).2.mp (d.full v p w)

theorem Flow.next (d : Flow P S u A R g) (v : 1 < N) (p : Generic P) (a : k.1 ∈ S)
    (w : Flag P g k) : Flag P g (succ k) :=
  d.turn a (d.full v p (d.second v p a w))

theorem Flow.from_hit (d : Flow P S u A R g) (v : 1 < N) (p : Generic P)
    (a : lineCell k s l ∈ hits P S) : Flag P g (succ k) := by
  have t := (line_hit a).1
  apply d.turn t
  cases s
  · exact d.full v p ((d.joins k t).2.mp (d.after_hit a))
  exact d.after_hit a

theorem Flow.orbit [NeZero N] (d : Flow P S u A R g) (v : 1 < N) (p : Generic P)
    (a : k.1 ∈ S) (t : Flag P g k) (e : k.1 = l.1) : Flag P g l := by
  have h (n : ℕ) : Flag P g (add k n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,index_zero] using t
    | succ n ih =>
      have f := d.next v p (k:=add k n) a ih
      rwa [succ,index_add,← Nat.cast_succ] at f
  have b : add k ((l.2-k.2).val : ℤ) = l := Prod.ext e (by simp [add])
  exact b ▸ h _

def Starts (P : Index N → Space) (S : Set Bool) (g : Socket N → Prop) :=
  ∀ k : Index N, k.1 ∈ S → Flag P g k

theorem Flow.starts [NeZero N] (d : Flow P S u A R g) (v : 1 < N) (p : Generic P)
    (f : ∀ b : Free S (marks P S), Flag P g (b.val,0)) : Starts P S g := by
  intro k a
  by_cases e : ∀ x, (marks P S x).1 ≠ k.1
  · exact d.orbit v p (k:=(k.1,0)) a (f ⟨k.1,a,e⟩) rfl
  push Not at e
  obtain ⟨x,h⟩ := e
  let y := readNames P S x
  have w : (arcIndex y).1 = k.1 := (arc_first y).trans h
  exact d.orbit v p (k:=succ (arcIndex y)) (w.symm ▸ a) (d.from_hit v p (cross_hit y)) w

theorem Flow.anchor (d : Flow P S u A R g) (f : Starts P S g) (a : l.1 ∈ S) :
    g (anchor P l) := by
  have t := (d.joins _ a).1.mp (f _ a)
  rw [port_ver,Bool.xor_false] at t
  exact t

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
