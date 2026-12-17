import ArborescentTopology.StraightDrawing

/-!
# Order on a directed segment and the weak intersection test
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

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

variable {x y : Source} {u v w t : ℝ} {k : α}

variable {g : ℝ → ℝ}

theorem Travels.inj (h : Travels g r b) : InjOn g (Ioo (-r) r) := by
  cases b
  · exact (show StrictAntiOn _ _ from h).injOn
  exact (show StrictMonoOn _ _ from h).injOn

theorem Travels.order (h : Travels g r b) (p : u ∈ Ioo (-r) r) (q : v ∈ Ioo (-r) r)
    (a : u < v) : b = decide (g u < g v) := by
  cases b
  · have t := (show StrictAntiOn _ _ from h) p q a
    simp [t.not_gt]
  have t := (show StrictMonoOn _ _ from h) p q a
  simp [t]

theorem Travels.inside (h : Travels g r b) (p : u ∈ Ioo (-r) r) (q : v ∈ Ioo (-r) r)
    (a : u < t) (l : t < v) : withinLeg (g u) (g v) (g t) := by
  have e : t ∈ Ioo (-r) r := ⟨p.1.trans a,l.trans q.2⟩
  cases b
  · have f : StrictAntiOn g _ := h
    exact .inr ⟨f e q l,f p e a⟩
  have f : StrictMonoOn g _ := h
  exact .inl ⟨f p e a,f e q l⟩

theorem Travels.between (h : Travels g r b) (p : u ∈ Ioo (-r) r) (q : v ∈ Ioo (-r) r)
    (e : t ∈ Ioo (-r) r) (l : u ≤ v) (a : g t ∈ uIcc (g u) (g v)) :
    t ∈ Icc u v := by
  cases b
  · have f : StrictAntiOn g _ := h
    rw [uIcc_of_ge (f.antitoneOn p q l)] at a
    exact ⟨le_of_not_gt fun w => a.2.not_gt (f e p w),le_of_not_gt fun w => a.1.not_gt (f q e w)⟩
  have f : StrictMonoOn g _ := h
  rw [uIcc_of_le (f.monotoneOn p q l)] at a
  exact ⟨le_of_not_gt fun w => a.1.not_gt (f e p w),le_of_not_gt fun w => a.2.not_gt (f q e w)⟩

theorem Finer.interval {P Q : β → Space} (h : Finer P Q) (s : Axis) {i j k}
    (a : withinLeg (s.get (Q i)) (s.get (Q j)) (s.get (Q k))) :
    s.get (P k) ∈ uIcc (s.get (P i)) (s.get (P j)) := by
  have l (i j) (b : s.get (Q i) < s.get (Q j)) : s.get (P i) ≤ s.get (P j) :=
    le_of_not_gt fun e => b.not_gt (h _ _ _ e)
  rcases a with ⟨u,v⟩|⟨u,v⟩
  · exact mem_uIcc_of_le (l _ _ u) (l _ _ v)
  exact mem_uIcc_of_ge (l _ _ u) (l _ _ v)

theorem Hit.weak [NeZero N] (a : Hit P i j) (h : Finer (G ∘ sampleAt s) P) :
    WeakHit G (sampleAt s i) (sampleAt s j) (width N) := by
  rw [WeakHit,← sample_next,← sample_previous]
  exact ⟨h.interval .x a.1,h.interval .y a.2⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
