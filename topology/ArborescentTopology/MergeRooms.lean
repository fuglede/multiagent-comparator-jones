import ArborescentTopology.Rooms

/-!
# Removing a connected open subarc and counting the regions it joins
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {V J L : Set Boundary}

def incident (A J : Set Boundary) := {U ∈ rooms A | (frontier U ∩ J).Nonempty}

theorem incident_sub (A J) : incident A J ⊆ rooms A := fun _ h => h.1

theorem incident_mono (h : J ⊆ L) : incident A J ⊆ incident A L :=
  fun _ v => ⟨v.1,v.2.mono (Set.inter_subset_inter_right _ h)⟩

theorem unaffected (e : B = A \ J) (b : IsClosed B) (s : J ⊆ A) (d : IsConnected J) :
    ∃ V ∈ rooms B, rooms A \ incident A J = rooms B \ {V} := by
  obtain ⟨x,m⟩ := d.nonempty
  have t : J ⊆ Bᶜ := by rw [e];exact fun _ k j => j.2 k
  let V := connectedComponentIn Bᶜ x
  have k : V ∈ rooms B := room b (t m)
  have l : J ⊆ V := d.isPreconnected.subset_connectedComponentIn m t
  refine ⟨V,k,?_⟩
  ext U
  constructor
  · rintro ⟨a,u⟩
    have q : U ∈ rooms B := by
      refine ⟨a.1,a.2.1,a.2.2.1.mono_right (e.subset.trans Set.sdiff_subset),?_⟩
      intro y h
      rw [e]
      exact ⟨a.2.2.2 h,fun p => u ⟨a,y,h,p⟩⟩
    exact ⟨q,fun r => Set.disjoint_left.mp a.2.2.1 ((show U = V from r).symm.subset (l m)) (s m)⟩
  rintro ⟨a,u⟩
  have q : U ∈ rooms A := by
    refine ⟨a.1,a.2.1,Set.disjoint_left.mpr ?_,a.2.2.2.trans (e.subset.trans Set.sdiff_subset)⟩
    intro y h v
    have p : y ∉ J := fun r => u (rooms_same a k h (l r))
    exact Set.disjoint_left.mp a.2.2.1 h (e.symm.subset ⟨v,p⟩)
  refine ⟨q,?_⟩
  rintro ⟨_,y,h,v⟩
  exact (e.subset (a.2.2.2 h)).2 v

theorem incident_count (a : (rooms A).Finite) (b : IsClosed B) (e : B = A \ J)
    (s : J ⊆ A) (d : IsConnected J) (n : (rooms A).ncard = (rooms B).ncard + 1) :
    (incident A J).ncard = 2 := by
  obtain ⟨V,v,w⟩ := unaffected e b s d
  have c := Set.ncard_sdiff (incident_sub A J) (a.subset (incident_sub A J))
  rw [w,Set.ncard_sdiff_singleton_of_mem v] at c
  have h := Set.ncard_le_ncard (incident_sub A J) a
  have g : (rooms B).Finite := by
    have z : rooms B ⊆ Insert.insert V (rooms B \ {V}) := by grind
    rw [← w] at z
    exact ((a.sdiff).insert _).subset z
  have p := Set.ncard_pos g |>.mpr ⟨V,v⟩
  omega

theorem pair_same (a : (rooms A).Finite) (s : J ⊆ L)
    (h : (incident A J).ncard = 2) (k : (incident A L).ncard = 2) :
    incident A J = incident A L :=
  Set.eq_of_subset_of_ncard_le (incident_mono s) (h.symm ▸ k.le)
    (a.subset (incident_sub A L))

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
