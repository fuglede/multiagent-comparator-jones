import ArborescentTopology.StraightSigns

/-!
# Proof of the endpoint condition for locally monotone curves with straight crossing charts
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

theorem Finer.leg {P Q : β → Space} (h : Finer P Q) (s : Axis) {i j k}
    (a : withinLeg (s.get (P i)) (s.get (P j)) (s.get (P k))) :
    withinLeg (s.get (Q i)) (s.get (Q j)) (s.get (Q k)) := by
  rcases a with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨h _ _ _ u,h _ _ _ v⟩
  exact .inr ⟨h _ _ _ u,h _ _ _ v⟩

theorem Hit.positive (h : Hit P i j) :
    decide (decide ((P i).1.1 < (P (succ i)).1.1) = decide ((P (pred j)).1.2 < (P j).1.2)) =
      forward P (i,j) := by
  rcases h.1.bounds.2.2.lt_or_gt with a|a <;> rcases h.2.bounds.2.2.lt_or_gt with b|b <;>
    simp [forward,mul_pos_iff,dx,dy,sub_pos,sub_neg,a,b,a.not_gt,b.not_gt]

theorem Accurate.read [NeZero N] (g : Accurate G D k (sampleAt s i) (sampleAt s j) (width N))
    (p : Generic P) (h : Finer (G ∘ sampleAt s) P) : Hit P i j ∧
    D.positive k = forward P (i,j) ∧ D.signAt k = signs P (i,j) := by
  obtain ⟨a,b,c,d,e,t⟩ := g
  rw [← sample_next] at a c
  rw [← sample_previous] at b d
  have v : Hit P i j := ⟨h.leg .x a,h.leg .y b⟩
  have x := h.strict (s:=.x) (i:=i) (j:=succ i) a.bounds.2.2
  have y := h.strict (s:=.y) (i:=pred j) (j:=j) b.bounds.2.2
  have z := h.strict (s:=.z) (i:=j) (j:=i) e.symm
  simp only [Axis.get,Function.comp_apply] at x y z
  have w : D.positive k = forward P (i,j) := by
    rw [← v.positive]
    simp only [Plan.positive,c,d,x,y]
  exact ⟨v,w,by simp only [Plan.signAt,v.sense p,w,t,z]⟩

theorem Drawn.samples [Finite α] (p : Drawn G D) : SamplesPlan G D := by
  obtain ⟨r,a,c⟩ := p.uniform
  obtain ⟨u,l,o⟩ := p.signs
  refine ⟨min r u,lt_min a l,fun N _ v s h P j f => ?_⟩
  obtain ⟨b,t⟩ := lt_min_iff.mp v
  constructor
  · intro i k w
    obtain ⟨x,g⟩ := c _ _ _ ⟨width_pos N,b⟩ (h.off i k) (w.no_step s) (w.weak f)
    exact ⟨x,spans_iff.mpr g⟩
  intro x i k g
  exact (o _ t _ _ _ (spans_iff.mp g)).read j f

theorem Drawn.reads [Fintype α] (p : Drawn G D) : Reads G D.pair :=
  p.samples.reads p.cont

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
