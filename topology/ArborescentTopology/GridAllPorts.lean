import ArborescentTopology.GridComponentFlow

/-!
# Uniqueness on the active strands and on the unused parts of each line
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

theorem Flow.before_end (d : Flow P S u A R g) (v : 1 < N) (p : Generic P) (r : g u)
    (f : Starts P S g) (h : coord P k s l ≤ coord P k s (succ k) ∨ k.1 ∉ S) :
    g (legPort P k s l false) := by
  refine from_edge (course_order d.x d.y k s) (d.lines k s) r (course_all d.x d.y _ _ _) ?_
  intro i _ t w
  by_cases a : k.1 ∈ S
  · by_cases e : i = k
    · subst i
      cases s
      · exact f k a
      exact d.second v p a (f k a)
    exact d.through (.inl e) (.inl (fun u => (t.trans_le (h.resolve_right (not_not.mpr a))).ne
      (by rw [u]))) w
  exact d.through (.inr a) (.inr a) w

theorem beyond_blank (v : 1 < N) (p : Generic P) (S : Set Bool)
    (t : coord P k s (succ k) < coord P k s l) : BlankAt P S k s l := by
  constructor
  · rintro ⟨_,rfl|rfl⟩
    · exact (coord_lt v p k s).not_gt t
    exact t.false
  exact fun a => t.not_gt (line_hit a).2.2

theorem Flow.after_end (d : Flow P S u A R g) (v : 1 < N) (p : Generic P) (r : g u)
    (h : coord P k s (succ k) ≤ coord P k s l) : g (legPort P k s l true) := by
  refine from_end (course_order d.x d.y k s) (d.lines k s) r (course_all d.x d.y _ _ _) ?_
  exact fun _ _ a => (d.runs _ _ _ (beyond_blank v p S (h.trans_lt a))).mpr

theorem Flow.all (d : Flow P S u A R g) (v : 1 < N) (p : Generic P) (r : g u) (f : Starts P S g) :
    ∀ x, g x := by
  intro x
  obtain ⟨k,s,l,_|_,rfl⟩ := port_all P x
  · rcases le_or_gt (coord P k s l) (coord P k s (succ k)) with t|t
    · exact d.before_end v p r f (.inl t)
    exact (d.runs _ _ _ (beyond_blank v p S t)).mpr (d.after_end v p r t.le)
  rcases le_or_gt (coord P k s (succ k)) (coord P k s l) with t|t
  · exact d.after_end v p r t
  by_cases a : l ≠ k ∨ k.1 ∉ S
  · exact d.through a (.inl (fun e => t.ne (by rw [e]))) (d.before_end v p r f (.inl t.le))
  have e := not_not.mp (not_or.mp a).1
  have b := not_not.mp (not_or.mp a).2
  subst l
  cases s
  · exact f k b
  exact d.second v p b (f k b)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
