import ArborescentTopology.TwoSides

/-!
# Jordan separation and the two regions along a regular strand
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {V J L : Set Boundary}

variable {α : Type} {a b c d t : ℝ} {z : Angle}

variable (C : Curve α)

variable [Fintype α]

theorem Curve.adjacent (k : b < a+2) (m : C.Free a b)
    (u : a < t) (v : t < b) :
    C.sides a b = {U ∈ rooms (Set.range C.run) | C.run (phase t) ∈ frontier U} := by
  ext U
  exact ⟨fun h => ⟨h.1,C.incident k m u v h⟩,
    fun h => ⟨h.1,_,h.2,_,gap_mem u v,rfl⟩⟩

theorem Curve.both (k : b < a+2) (m : C.Free a b) (h : a < b) :
    ∃ U V : Set Boundary, U ≠ V ∧ ∀ t ∈ Set.Ioo a b,
      {W ∈ rooms (Set.range C.run) | C.run (phase t) ∈ frontier W} = {U,V} := by
  obtain ⟨U,V,e,t⟩ := Set.ncard_eq_two.mp (C.two h k m)
  exact ⟨U,V,e,fun _ z => (C.adjacent k m z.1 z.2).symm.trans t⟩

def simple (f : Angle → Boundary) (a : Continuous f) (b : Function.Injective f) : Curve (Fin 0) :=
  ⟨f,a,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun _ _ h => .inl (b h)⟩

theorem entire_border {f : Angle → Boundary} (a : Continuous f) (b : Function.Injective f)
    (k : U ∈ rooms (Set.range f)) : frontier U = Set.range f := by
  let C := simple f a b
  refine Set.Subset.antisymm k.2.2.2 ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨t,rfl⟩ := phase_quotient.surjective z
  have v : C.Free (t-1/2) (t+1/2) := fun _ _ i => Fin.elim0 i
  have d : t+1/2 < t-1/2+2 := by linarith
  have e : C.sides (t-1/2) (t+1/2) = rooms (Set.range C.run) := by
    refine Set.eq_of_subset_of_ncard_le (incident_sub _ _) ?_ C.regions.1
    rw [C.regions.2,C.two (by linarith) d v,Fintype.card_fin]
  exact C.incident d v (show t-1/2 < t by linarith) (by linarith) (e.symm.subset k)

/-- Every topological circle on the sphere separates it into two
connected open regions, each having the whole circle as its frontier. -/
theorem jordan {f : Angle → Boundary} (a : Continuous f) (b : Function.Injective f) :
    ∃ U V : Set Boundary, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = (Set.range f)ᶜ ∧
      frontier U = Set.range f ∧ frontier V = Set.range f := by
  have t : (rooms (Set.range f)).ncard = 2 := by
    simpa only [simple,Fintype.card_fin,Nat.zero_add] using (simple f a b).regions.2
  obtain ⟨U,V,e,h⟩ := Set.ncard_eq_two.mp t
  have u : U ∈ rooms (Set.range f) := h.symm.subset (.inl rfl)
  have v : V ∈ rooms (Set.range f) := h.symm.subset (.inr rfl)
  refine ⟨U,V,u.1,v.1,u.2.1,v.2.1,Set.disjoint_left.mpr
    (fun _ x y => e (rooms_same u v x y)),?_,entire_border a b u,entire_border a b v⟩
  refine Set.Subset.antisymm (Set.union_subset (Set.disjoint_left.mp u.2.2.1)
    (Set.disjoint_left.mp v.2.2.1)) ?_
  intro x m
  have j := h.subset (room (isCompact_range a).isClosed m)
  have r := mem_connectedComponentIn m
  rcases j with p|p
  · exact .inl (p.subset r)
  exact .inr ((Set.mem_singleton_iff.mp p).subset r)

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
