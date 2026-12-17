import ArborescentTopology.EightSpan

/-!
# Connectivity of the knot complement and of each square without corners
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

open Comparison Patch

theorem connected_access [ConnectedSpace X] {U : Set X} (h : Access U) :
    IsConnected U := by
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  obtain ⟨x,_,a⟩ := h.dense o univ_mem
  refine ⟨⟨x,a⟩,?_⟩
  intro L R l r b m n
  by_contra t
  let J (S : Set X) := interior (S ∪ Uᶜ)
  have f (S : Set X) (s : IsOpen S) : S ⊆ J S :=
    interior_maximal Set.subset_union_left s
  have g : Set.univ ⊆ J L ∪ J R := by
    intro y _
    by_cases v : y ∈ U
    · exact (b v).imp (fun k => f L l k) (fun k => f R r k)
    obtain ⟨V,p,_,c⟩ := h y v _ univ_mem
    by_cases d : (V ∩ U ∩ L).Nonempty
    · left
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset p (fun z k => ?_)
      by_cases j : z ∈ U
      · left
        rcases b j with w|w
        · exact w
        obtain ⟨q,⟨_,u⟩,s⟩ := c.2 L R l r (fun _ a => b a.2) d ⟨z,⟨k,j⟩,w⟩
        exact (t ⟨q,u,s⟩).elim
      exact .inr j
    right
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset p (fun z k => ?_)
    by_cases j : z ∈ U
    · exact .inl ((b j).resolve_left (fun w => d ⟨z,⟨k,j⟩,w⟩))
    exact .inr j
  obtain ⟨s,_,i⟩ := m
  obtain ⟨q,_,j⟩ := n
  obtain ⟨y,_,u,v⟩ := isPreconnected_univ (J L) (J R) isOpen_interior isOpen_interior g
    ⟨s,trivial,f L l i⟩ ⟨q,trivial,f R r j⟩
  obtain ⟨z,⟨d,e⟩,k⟩ := h.dense y (inter_mem (mem_interior_iff_mem_nhds.mp u)
    (mem_interior_iff_mem_nhds.mp v))
  exact t ⟨z,k,d.resolve_right (fun w => w k),e.resolve_right (fun w => w k)⟩

theorem complement_connected {K : Set RoundThree} (h : Direct.AdmissibleCover K) :
    IsConnected Kᶜ := by
  have := round_manifold.connected
  obtain ⟨_,_,_,_,_,_,t,v,_⟩ := h
  exact connected_access (access t v)

theorem mid : (0:I) < half ∧ half < 1 := by
  change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1
  norm_num

theorem panel_connected : IsPreconnected tipsᶜ := by
  have e : tipsᶜ = ((Set.Ioo (0:I) 1) ×ˢ Set.univ) ∪
      (Set.univ ×ˢ (Set.Ioo (0:I) 1)) := by
    ext x
    have d (z : I) : (0 < z ∧ z < 1) ↔ ¬ (z = 0 ∨ z = 1) := by
      rw [not_or,lt_iff_le_and_ne,lt_iff_le_and_ne]
      simp [show (0:I) ≤ z from bot_le,show z ≤ 1 from le_top,ne_comm]
    simp only [tips,Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_union,Set.mem_prod,
      Set.mem_univ,Set.mem_Ioo,d,true_and,and_true]
    tauto
  rw [e]
  exact IsPreconnected.union (half,half) ⟨mid,trivial⟩ ⟨trivial,mid⟩
    (isPreconnected_Ioo.prod isPreconnected_univ) (isPreconnected_univ.prod isPreconnected_Ioo)

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
