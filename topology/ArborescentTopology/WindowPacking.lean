import ArborescentTopology.WindowNeighbor

/-!
# Gathering all lines of a window in a single block without changing their order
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

variable {R A : Index N → Space} {B : Set Space} {r : Axis}

theorem Packed.transfer (p : Packed V P s)
    (w : ∀ k, k ≠ i → Q k = P k) (b : i ∉ V)
    (u : ∀ k ∈ V, s.get (Q i) < s.get (Q k)) : Packed V Q s := by
  intro k a j c l f g
  have v {k} (d : k ∈ V) : k ≠ i := fun e => b (e ▸ d)
  by_cases e : l = i
  · subst l
    exact False.elim ((u _ a).not_gt f)
  rw [w k (v a),w l e] at f
  rw [w l e,w j (v c)] at g
  exact p k a j c l f g

def UpperBlock (V W : Set (Index N)) (P : Index N → Space) (s : Axis) :=
  V ⊆ W ∧ ∀ i ∈ V, ∀ j ∈ W, s.get (P i) < s.get (P j) → j ∈ V

theorem UpperBlock.remove (h : UpperBlock V W P s)
    (u : ∀ k ∈ V, s.get (P i) ≤ s.get (P k)) : UpperBlock (V \ {i}) W P s := by
  refine ⟨sdiff_subset.trans h.1,fun k a j b t => ⟨h.2 k a.1 j b t,?_⟩⟩
  rintro (rfl : j = i)
  exact (u _ a.1).not_gt t

theorem UpperBlock.successor (h : UpperBlock V W P s) (p : Generic P) (u : i ∈ V)
    (w : ∀ k ∈ V, s.get (P i) ≤ s.get (P k)) (a : j ∈ V \ {i})
    (b : ∀ k ∈ V \ {i}, s.get (P j) ≤ s.get (P k)) : NextInside W P s i j := by
  have e : j ≠ i := a.2
  refine ⟨(w j a.1).lt_of_ne ((axis_generic.mp p s).ne e.symm),fun k d t =>
    b k ⟨h.2 i u k d t,?_⟩⟩
  rintro (rfl : k = i)
  exact t.false

theorem UpperBlock.transport (h : UpperBlock V W P s) (g : TraceIn W B s P Q) :
    UpperBlock V W Q s :=
  ⟨h.1,fun i a j b t => h.2 i a j b ((g.order (h.1 a) b).mpr t)⟩

theorem UpperBlock.extend [NeZero N] (h : UpperBlock V W P s) (p : InBox W B P)
    (r : Rectangular B) (u : i ∈ V) (w : ∀ k ∈ V, s.get (P i) ≤ s.get (P k))
    (l : Packed (V \ {i}) P s) : ∃ Q, TraceIn W B s P Q ∧ Packed V Q s := by
  rcases (V \ {i}).eq_empty_or_nonempty with m|m
  · refine ⟨P,.start p,fun k a j b _ f g => ?_⟩
    have d := sdiff_eq_empty.mp m
    have e : k = i := d a
    have t : j = i := d b
    subst k j
    exact False.elim (f.not_gt g)
  obtain ⟨j,a,b⟩ := exists_min_image _ (s.get ∘ P) (toFinite _) m
  have t := h.successor p.1 u w a b
  obtain ⟨Q,g,e,d,f⟩ := t.close p r (h.1 u) (h.1 a.1)
  have c (k) (v : k ∈ V \ {i}) : s.get (Q j) ≤ s.get (Q k) := by
    rw [e j a.2,e k v.2]
    exact b k v
  have q := l.transfer e (by simp) (fun k v => d.trans_le (c k v))
  exact ⟨Q,g,by simpa only [insert_sdiff_self_of_mem u] using q.insert g.ends.2.1.1 a c d f⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
