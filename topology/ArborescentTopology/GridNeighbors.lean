import ArborescentTopology.GridHeights

/-!
# Splitting the ordered list of columns at an adjacent transposition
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

theorem Columns.split (h : Columns P Q i j) (g : Sorted P .x R) :
    ∃ A B, R = A ++ i :: j :: B := by
  obtain ⟨A,T,e⟩ := List.append_of_mem (g.all i)
  have f : (A ++ i :: T).Pairwise fun a b => (P a).1.1 < (P b).1.1 := e ▸ g.order
  obtain ⟨_,u,v⟩ := List.pairwise_append.mp f
  have t : j ∈ T := by
    rcases List.mem_append.mp (e ▸ g.all j) with a|a
    · exact (h.lt.not_gt (v _ a _ (.head _))).elim
    exact (List.mem_cons.mp a).resolve_left h.ne.symm
  obtain ⟨C,B,rfl⟩ := List.append_of_mem t
  refine ⟨A,B,e.trans ?_⟩
  have a : C = [] := by
    by_contra r
    obtain ⟨k,w⟩ := List.exists_mem_of_ne_nil C r
    obtain ⟨l,m⟩ := List.pairwise_cons.mp u
    have d := l k (List.mem_append_left _ w)
    have b := (List.pairwise_append.mp m).2.2 k w j (.head _)
    exact (h.far (fun e => d.ne (by rw [e])) (fun e => b.ne (by rw [e]))).elim d.not_gt b.not_gt
  rw [a,List.nil_append]

theorem Sorted.omit_pair (g : Sorted P .x (A ++ i :: j :: B)) (a : k ∈ A ++ B) :
    k ≠ i ∧ k ≠ j := by
  have t := List.nodup_append.mp g.unique
  obtain ⟨e,d⟩ := List.nodup_cons.mp t.2.1
  rcases List.mem_append.mp a with c|c
  · exact ⟨t.2.2 _ c i (.head _),t.2.2 _ c j (.tail _ (.head _))⟩
  exact ⟨fun f => e (.tail _ (f ▸ c)),fun f => (List.nodup_cons.mp d).1 (f ▸ c)⟩

theorem Columns.sorted (h : Columns P Q i j) (g : Sorted P .x (A ++ i :: j :: B)) :
    Sorted Q .x (A ++ j :: i :: B) := by
  have t := (List.Perm.swap i j B).append_left A
  refine ⟨fun k => t.mem_iff.mpr (g.all k),?_⟩
  have r (k) (e : k ∈ A ++ B) (l) :
      ((P k).1.1 < (P l).1.1 ↔ (Q k).1.1 < (Q l).1.1) ∧
      ((P l).1.1 < (P k).1.1 ↔ (Q l).1.1 < (Q k).1.1) := by
    obtain ⟨a,b⟩ := g.omit_pair e
    exact ⟨h.fixed _ _ (by simp [Paired,a.symm,b.symm]),h.fixed _ _ (by simp [Paired,a.symm,b.symm])⟩
  obtain ⟨a,b,c⟩ := List.pairwise_append.mp g.order
  obtain ⟨d,w⟩ := List.pairwise_cons.mp b
  obtain ⟨e,f⟩ := List.pairwise_cons.mp w
  refine List.pairwise_append.mpr ⟨a.imp_of_mem (fun m _ => (r _ (List.mem_append_left _ m) _).1.mp),
    List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,?_⟩⟩,?_⟩
  · intro l m
    rcases List.mem_cons.mp m with rfl|u
    · exact h.gt
    exact (r _ (List.mem_append_right _ u) _).2.mp (e _ u)
  · exact fun _ m => (r _ (List.mem_append_right _ m) _).2.mp (d _ (.tail _ m))
  · exact f.imp_of_mem (fun m _ => (r _ (List.mem_append_right _ m) _).1.mp)
  exact fun _ m _ n => (r _ (List.mem_append_left _ m) _).1.mp
    (c _ m _ ((List.Perm.swap i j B).mem_iff.mp n))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
