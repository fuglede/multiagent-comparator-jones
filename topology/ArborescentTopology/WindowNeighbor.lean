import ArborescentTopology.WindowSlide

/-!
# Packing a new least line against a consecutive block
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

def Packed (V : Set (Index N)) (P : Index N → Space) (s : Axis) :=
  ∀ i ∈ V, ∀ j ∈ V, ∀ k, s.get (P i) < s.get (P k) → s.get (P k) < s.get (P j) → k ∈ V

theorem Packed.fixed (p : Packed V P s) (h : TraceIn W B r P Q) (t : s ≠ r) : Packed V Q s := by
  unfold Packed at *
  simp only [← h.fixed t]
  exact p

theorem Packed.insert (p : Packed V P s) (q : Generic P) (a : j ∈ V)
    (b : ∀ k ∈ V, s.get (P j) ≤ s.get (P k))
    (l : s.get (P i) < s.get (P j))
    (w : ∀ k, s.get (P k) < s.get (P j) → s.get (P k) < s.get (P i) ∨ k = i) :
    Packed (Insert.insert i V) P s := by
  rintro k (rfl|u) m (rfl|v) t e f
  · exact False.elim (e.not_gt f)
  · rcases lt_trichotomy (s.get (P t)) (s.get (P j)) with g|g|g
    · exact (w t g).elim (fun h => False.elim (e.not_gt h)) (fun h => .inl h)
    · exact .inr ((show t = j from axis_generic.mp q s g).symm ▸ a)
    exact .inr (p j a m v _ g f)
  · exact False.elim (((l.trans_le (b k u)).trans e).not_gt f)
  exact .inr (p k u m v _ e f)

variable [NeZero N]

theorem gap_before (t : s.get (P i) < s.get (P j)) :
    ∃ x ∈ Ioo (s.get (P i)) (s.get (P j)), ∀ k, s.get (P k) < s.get (P j) → s.get (P k) < x := by
  let D := {k | s.get (P k) < s.get (P j)}
  obtain ⟨k,g,w⟩ := exists_max_image D (s.get ∘ P) (toFinite _) ⟨i,t⟩
  obtain ⟨x,b,c⟩ := exists_between (show s.get (P k) < s.get (P j) from g)
  exact ⟨x,⟨lt_of_le_of_lt (w i t) b,c⟩,fun l u => lt_of_le_of_lt (w l u) b⟩

theorem NextInside.close (m : NextInside W P s i j) (p : InBox W B P) (h : Rectangular B)
    (u : i ∈ W) (w : j ∈ W) :
    ∃ Q, TraceIn W B s P Q ∧ (∀ k, k ≠ i → Q k = P k) ∧ s.get (Q i) < s.get (Q j) ∧
      ∀ k, s.get (Q k) < s.get (Q j) → s.get (Q k) < s.get (Q i) ∨ k = i := by
  obtain ⟨x,⟨g,b⟩,f⟩ := gap_before m.1
  have t : x ∉ others P i s := by
    rintro ⟨k,_,e⟩
    change s.get (P k) = x at e
    exact (f k (e ▸ b)).ne e
  have e : j ≠ i := fun a => m.1.ne (by rw [a])
  refine ⟨_,m.slide p h u w (mem_uIcc_of_le g.le b.le) t,
    fun _ a => adjust_rest a _ _ _,?_,?_⟩
  · rwa [adjust_at,adjust_rest e]
  intro k a
  by_cases d : k = i
  · exact .inr d
  rw [adjust_rest d,adjust_rest e] at a
  rw [adjust_at,adjust_rest d]
  exact .inl (f k a)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
