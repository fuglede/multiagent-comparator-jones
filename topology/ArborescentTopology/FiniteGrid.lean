import ArborescentTopology.ProjectionFaces

/-!
# Separating compact plane sets with zeros on finitely many coordinate lines
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {S T : Set ℝ} {D E : Set Plane}

def Grid (D E : Set Plane) (S : Set ℝ) :=
  ∃ (f : Plane → ℝ) (T : Set ℝ), Continuous f ∧ T.Finite ∧ Disjoint S T ∧
    (∀ x ∈ D, 0 < f x) ∧ (∀ x ∈ E, f x < 0) ∧ ∀ x, f x = 0 → x.1 ∈ T ∨ x.2 ∈ T

theorem Grid.union {A : Set Plane} (h : Grid D E S) (k : Grid A E S) : Grid (D ∪ A) E S := by
  obtain ⟨f,s,a,b,c,p,u,v⟩ := h
  obtain ⟨g,t,d,e,w,q,l,m⟩ := k
  refine ⟨fun x => max (f x) (g x),s ∪ t,a.max d,b.union e,c.union_right w,?_,?_,?_⟩
  · rintro x (h|h)
    · exact lt_max_of_lt_left (p x h)
    exact lt_max_of_lt_right (q x h)
  · exact fun x h => max_lt (u x h) (l x h)
  intro x r
  rcases max_eq_iff.mp r with h|h
  · exact (v x h.1).imp Or.inl Or.inl
  exact (m x h.1).imp Or.inr Or.inr

theorem dist_finite (x : ℝ) {r : ℝ} (a : 0 < r) : {y | dist y x = r}.Finite := by
  apply ((Set.finite_singleton (x-r)).insert (x+r)).subset
  intro y h
  change dist y x = r at h
  rw [Real.dist_eq,abs_eq a.le] at h
  exact h.imp (fun e => show y = x+r by linarith) (fun e => show y = x-r by linarith)

theorem grid (d : IsCompact D) (e : IsClosed E) (h : Disjoint D E) (s : S.Finite) :
    Grid D E S := by
  refine d.induction_on (p := fun U => Grid U E S) ?_ ?_ (fun _ _ => Grid.union) ?_
  · exact ⟨fun _ => -1,∅,continuous_const,Set.finite_empty,disjoint_bot_right,
      fun _ h => h.elim,fun _ _ => by norm_num,fun _ h => by norm_num at h⟩
  · rintro U V i ⟨f,t,a,b,c,p,u,v⟩
    exact ⟨f,t,a,b,c,fun x k => p _ (i k),u,v⟩
  intro x m
  obtain ⟨u,b,k⟩ := Metric.isOpen_iff.mp e.isOpen_compl x (Set.disjoint_left.mp h m)
  obtain ⟨r,⟨a,l⟩,j⟩ := (Set.Ioo_infinite b).exists_notMem_finite
    ((s.image (fun z => dist z x.1)).union (s.image (fun z => dist z x.2)))
  refine ⟨Metric.ball x r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ a),
    fun y => r - dist y x,_,continuous_const.sub (continuous_id.dist continuous_const),
    (dist_finite x.1 a).union (dist_finite x.2 a),?_,fun y z => sub_pos.mpr z,?_,?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro y v (t|t)
    · exact j (.inl ⟨y,v,t⟩)
    exact j (.inr ⟨y,v,t⟩)
  · intro y z
    exact sub_neg.mpr (l.trans_le (le_of_not_gt (fun t => k (Metric.mem_ball.mpr t) z)))
  intro y z
  have t := (sub_eq_zero.mp z).symm
  rw [Prod.dist_eq] at t
  exact (max_eq_iff.mp t).imp (fun m => Or.inl m.1) (fun m => Or.inr m.1)

theorem grid_finite (a : S.Finite) (b : T.Finite) (k : Disjoint S T) :
    {x : Plane | (x.1 ∈ S ∨ x.2 ∈ S) ∧ (x.1 ∈ T ∨ x.2 ∈ T)}.Finite := by
  apply ((a.prod b).union (b.prod a)).subset
  rintro x ⟨p|p,q|q⟩
  · exact (Set.disjoint_left.mp k p q).elim
  · exact .inl ⟨p,q⟩
  · exact .inr ⟨q,p⟩
  exact (Set.disjoint_left.mp k p q).elim

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
