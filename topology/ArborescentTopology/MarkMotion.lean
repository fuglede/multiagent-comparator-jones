import ArborescentTopology.MarkSpacing

/-!
# Lifting the outgoing angular distances after perturbing the marked points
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

open CircuitOrder

theorem full_lap (x : Angle) : CircuitOrder.dist x x = 2 := by
  refine CircuitOrder.unique (by norm_num) le_rfl ?_
  rw [sub_self]
  exact phase_iff.mpr ⟨1,by norm_num⟩

theorem Room.motion (t : Room m r) (p : Function.Injective m) {u : α → ℝ}
    (a : ∀ i, u i ∈ Icc (-r) r) {i j} (b : (m j).1 = (m i).1) :
    CircuitOrder.dist (shift (m i) (u i)).2 (shift (m j) (u j)).2 =
      CircuitOrder.dist (m i).2 (m j).2 + u j - u i := by
  by_cases e : i = j
  · subst j
    rw [full_lap,full_lap,add_sub_cancel_right]
  have v := short (show (m i).2 ≠ (m j).2 from fun g => e (p (Prod.ext b.symm g)))
  have d := subtract (v.trans_eq (full_lap (m i).2).symm)
  rw [full_lap] at d
  refine CircuitOrder.unique (by linarith [t i j,(a j).1,(a i).2])
    (by linarith [t j i,(a j).2,(a i).1]) ?_
  change phase (CircuitOrder.dist _ _) + phase (u j) - phase (u i) =
    ((m j).2 + phase (u j)) - ((m i).2 + phase (u i))
  rw [CircuitOrder.value]
  abel

theorem Room.weaken (t : Room m r) (u : α → ℝ) (a : ∀ i, u i ∈ Icc (-r) r) (i j k)
    (b : CircuitOrder.dist (m i).2 (m j).2 < CircuitOrder.dist (m i).2 (m k).2) :
    CircuitOrder.dist (m i).2 (m j).2 + u j < CircuitOrder.dist (m i).2 (m k).2 + u k := by
  have v := t j k
  rw [subtract b] at v
  linarith [(a k).1,(a j).2]

theorem Room.preserves (t : Room m r) (p : Function.Injective m)
    {g : α → Source} (a : ∀ i, g i ∈ arc (m i) r) : SameOrder m g := by
  choose u l e using a
  refine ⟨fun i => by rw [← e i];rfl,?_⟩
  intro i j k b c
  rw [← e i,← e j,← e k,t.motion p l b,t.motion p l c,sub_le_sub_iff_right]
  rcases lt_trichotomy (CircuitOrder.dist (m i).2 (m j).2)
      (CircuitOrder.dist (m i).2 (m k).2) with v|v|v
  · exact iff_of_true v.le (t.weaken u l _ _ _ v).le
  · have w := congrArg phase v
    rw [CircuitOrder.value,CircuitOrder.value] at w
    have d := p (Prod.ext (b.trans c.symm) (sub_left_inj.mp w))
    simp only [d,le_refl]
  exact iff_of_false v.not_ge (t.weaken u l _ _ _ v).not_ge

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
