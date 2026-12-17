import ArborescentTopology.OuterTiles

/-!
# A finite disjoint cover of the seam intersection with at most one mark per piece
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set
open Screen.Winding (point)

variable {A : Set Plane} {B F : Set Boundary} {q : Boundary}

theorem avoids_barrier (k : IsCompact A) (c : IsConnected B) (m : q ∈ B)
    (u : frontier A ⊆ point q ⁻¹' Bᶜ) : Disjoint (point q '' A) B := by
  let T := point q '' A
  have v := (point_open q).isOpenMap.image_interior_subset A
  have e : q ∉ T := by
    rintro ⟨x,_,h⟩
    exact (plane q x).prop h
  have o : IsOpen Tᶜ := (k.image (point_open q).continuous).isClosed.isOpen_compl
  apply Disjoint.symm
  apply disjoint_left.mpr
  have b : B ⊆ Tᶜ ∪ interior T := by
    intro x h
    apply or_iff_not_imp_left.mpr
    intro n
    obtain ⟨y,a,rfl⟩ := not_not.mp n
    apply v
    refine ⟨y,?_,rfl⟩
    by_contra g
    exact u (show y ∈ frontier A by rw [k.isClosed.frontier_eq];exact ⟨a,g⟩) h
  exact fun _ h => c.isPreconnected.subset_left_of_subset_union o isOpen_interior
    (disjoint_left.mpr (fun _ a b => a (interior_subset b))) b ⟨q,m,e⟩ h

def Separated (q : Boundary) (R : Set (Set Plane)) :=
  ∀ A ∈ R, IsCompact A ∧ IsConnected A ∧ Shrinkable A ∧
    ((point q '' A) ∩ Ball.corners).Subsingleton

theorem separate_marks (k : Planar (forget ⁻¹' F)) :
    ∃ (q : Boundary) (R : Set (Set Plane)), R.Finite ∧ R.PairwiseDisjoint id ∧ Separated q R ∧
      ∀ x ∈ F, ∃ A ∈ R, x ∈ point q '' interior A := by
  have t : IsCompact F := by
    rw [← image_preimage_eq_of_subset (show F ⊆ range forget from fun x _ => forget_onto x)]
    obtain ⟨D,c,_,e⟩ := k
    rw [← e]
    exact (c.image wrap_quotient.continuous).image forget_continuous
  obtain ⟨B,h,c,d,s⟩ := barrier k
  obtain ⟨q,l⟩ := c.nonempty
  have w (x) (a : x ∈ F) : x ≠ q := by rintro rfl;exact disjoint_left.mp d a l
  have f : IsCompact (coords q '' F) :=
    t.image_of_continuousOn (fun x a => (coords_cont (w x a)).continuousWithinAt)
  have z : coords q '' F ⊆ point q ⁻¹' Bᶜ := by
    rintro _ ⟨x,a,rfl⟩
    rw [mem_preimage,point_coords (w _ a)]
    exact disjoint_left.mp d a
  obtain ⟨R,g,p,n,u⟩ := outer_tiles f (h.isClosed.isOpen_compl.preimage (point_open q).continuous) z
  refine ⟨q,R,g,p,?_,?_⟩
  · intro A a
    obtain ⟨b,i,y,m⟩ := n _ a
    exact ⟨b,i,y,s _ (b.image (point_open q).continuous)
      (i.image _ (point_open q).continuous.continuousOn) (avoids_barrier b c l m)⟩
  intro x a
  obtain ⟨A,b,v⟩ := u _ ⟨x,a,rfl⟩
  exact ⟨A,b,_,v,point_coords (w _ a)⟩

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
