import ArborescentTopology.EulerFaces

/-!
# Complementary regions as open subsets of the projection sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {V J L : Set Boundary}

/-- Actual complementary components, with their boundaries retained. -/
def rooms (A : Set Boundary) := {U | IsOpen U ∧ IsConnected U ∧ Disjoint U A ∧ frontier U ⊆ A}

theorem room (a : IsClosed A) (m : x ∉ A) : connectedComponentIn Aᶜ x ∈ rooms A :=
  ⟨a.isOpen_compl.connectedComponentIn,
    ⟨⟨x,mem_connectedComponentIn m⟩,isPreconnected_connectedComponentIn⟩,
    Set.disjoint_left.mpr (connectedComponentIn_subset _ _),border a _⟩

theorem in_room (a : U ∈ rooms A) (h : x ∈ U) (v : IsPreconnected V)
    (w : x ∈ V) (b : V ⊆ Aᶜ) : V ⊆ U := by
  refine v.subset_left_of_subset_union a.1 isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun x m k => k (subset_closure m))) ?_ ⟨x,w,h⟩
  intro y m
  exact or_iff_not_imp_left.mpr fun k z => b m (a.2.2.2 (by rw [a.1.frontier_eq];exact ⟨z,k⟩))

theorem room_eq (a : U ∈ rooms A) (m : x ∈ U) :
    U = connectedComponentIn Aᶜ x := by
  have b : U ⊆ Aᶜ := Set.disjoint_left.mp a.2.2.1
  exact Set.Subset.antisymm (a.2.1.isPreconnected.subset_connectedComponentIn m b)
    (in_room a m isPreconnected_connectedComponentIn (mem_connectedComponentIn (b m))
      (connectedComponentIn_subset _ _))

theorem rooms_same (a : U ∈ rooms A) (b : V ∈ rooms A) (m : x ∈ U) (n : x ∈ V) : U = V :=
  (room_eq a m).trans (room_eq b n).symm

theorem rooms_count (a : IsClosed A) [Finite (Faces A)] :
    (rooms A).Finite ∧ (rooms A).ncard = Nat.card (Faces A) := by
  let r := Function.surjInv (ConnectedComponents.surjective_coe (α := ↥(Aᶜ)))
  have d (i) : ConnectedComponents.mk (r i) = i :=
    Function.rightInverse_surjInv ConnectedComponents.surjective_coe _
  let f (i) := connectedComponentIn Aᶜ (r i).val
  have t : Function.Injective f := by
    intro i j h
    have m : (r j).val ∈ f i := h.symm ▸ mem_connectedComponentIn (r j).prop
    exact (d i).symm.trans ((same_face m).trans (d j))
  have b : rooms A = Set.range f := by
    ext U
    constructor
    · intro u
      obtain ⟨x,h⟩ := u.2.1.nonempty
      let z : ↥(Aᶜ) := ⟨x,Set.disjoint_left.mp u.2.2.1 h⟩
      let i := ConnectedComponents.mk z
      refine ⟨i,?_⟩
      have e : connectedComponent (r i) = connectedComponent z := ConnectedComponents.coe_eq_coe.mp (d i)
      change connectedComponentIn _ _ = U
      rw [connectedComponentIn_eq_image (r i).prop,e,room_eq u h,connectedComponentIn_eq_image z.prop]
    rintro ⟨i,rfl⟩
    exact room a (r i).prop
  rw [b]
  exact ⟨Set.finite_range f,Set.ncard_range_of_injective t⟩

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
