import ArborescentTopology.WindowTurn

/-!
# Comparing an exchange of an interior line with at most one exterior line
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

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable [NeZero N] {v : 1 < N} {p : Generic P} {q : Generic Q}

theorem Along.exchangeY {B D} (h : Along P Q i .y) (v : 1 < N)
    (p : Generic P) (q : Generic Q) (u : i ∈ W) (b : j ∉ W) (w : Passed P Q i .y = {j})
    (r : BoundsBox P W V B) (t : BoundsBox Q W V D) : Exchange v p q W V := by
  apply Exchange.unturn
  apply h.rotate.exchangeX v p.rotate q.rotate _ _ (passed_single w) r.rotate t.rotate
  · rwa [mem_preimage,rev_rev]
  rwa [mem_preimage,rev_rev]

def ExteriorPass (W : Set (Index N)) (P Q : Index N → Space) (i : Index N) (s : Axis) :=
  ∀ j ∈ Passed P Q i s, j ∉ W

theorem Along.exchange {B D} (h : Along P Q i s) (v : 1 < N) (p : Generic P) (q : Generic Q)
    (u : i ∈ W) (z : s ≠ .z) (w : (Passed P Q i s).Subsingleton)
    (d : ExteriorPass W P Q i s) (r : BoundsBox P W V B) (t : BoundsBox Q W V D) :
    Exchange v p q W V := by
  rcases (Passed P Q i s).eq_empty_or_nonempty with m|⟨j,l⟩
  · have a := h.unchanged p q m
    have g : Parallel P Q := ⟨a .x,a .y⟩
    refine ⟨signs P,signs Q,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun c => ?_⟩
    rw [g.signs_eq (a .z)]
    exact .basic (.inl (g.together v p q _))
  have b := d j l
  have a := w.eq_singleton_of_mem l
  cases s
  · exact h.exchangeX v p q u b a r t
  · exact h.exchangeY v p q u b a r t
  exact False.elim (z rfl)

omit [NeZero N] in
theorem ExteriorPass.order (e : ExteriorPass W P Q i s) (h : Along P Q i s)
    (p : Generic P) (q : Generic Q) (a : k ∈ W) (b : l ∈ W) :
    s.get (P k) < s.get (P l) ↔ s.get (Q k) < s.get (Q l) :=
  h.order_same p q (fun t => e k t a) (fun u => e l u b)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
