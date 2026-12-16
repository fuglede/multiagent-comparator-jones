import ArborescentTopology.AnnularJoin

/-!
# Connectedness of the total space over the ball and sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open Ball Three

theorem BranchMap.connected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] [ConnectedSpace Y] {p : X → Y} {τ : X → X} {B : Set Y}
    (h : BranchMap p τ B) (a : B.Nonempty) : ConnectedSpace X := by
  obtain ⟨y,e⟩ := a
  obtain ⟨x,rfl⟩ := h.quotient.surjective y
  have t {U : Set X} (c : IsClopen U) (n : U.Nonempty) : x ∈ U := by
    have d : IsClopen (p '' U) :=
      ⟨h.quotient.continuous.isClosedMap _ c.1,h.openMap _ c.2⟩
    have g : p x ∈ p '' U := by rw [d.eq_univ (Set.image_nonempty.mpr n)];exact trivial
    obtain ⟨z,f,b⟩ := g
    rw [h.orbit,(h.fixed x).mp e,or_self] at b
    rwa [← b]
  have : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro S c
    by_cases g : S = ∅
    · exact .inl g
    refine .inr (Set.eq_univ_of_forall (fun y => ?_))
    by_contra v
    exact t c.compl ⟨y,v⟩ (t c (Set.nonempty_iff_ne_empty.mpr g))
  exact ⟨⟨x⟩⟩

theorem ball_connected : ConnectedSpace Ball := by
  have : ConnectedSpace Boundary := projection.surjective.connectedSpace projection.continuous
  exact pt_onto.connectedSpace pt_quotient.continuous

theorem round_connected : ConnectedSpace RoundThree := by
  have := ball_connected
  have : ConnectedSpace Model := by
    rw [connectedSpace_iff_univ]
    have e : (Set.univ : Set Model) = Set.range (hem false) ∪ Set.range (hem true) := by
      symm
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨⟨i,y⟩,rfl⟩ := stitch_onto x
      cases i
      · exact .inl ⟨y,rfl⟩
      exact .inr ⟨y,rfl⟩
    rw [e]
    let p := mark (false,false)
    have g : hem false (pt 1 p) = hem true (pt 1 p) :=
      hem_eq.mpr ⟨rfl,.inr ⟨p,rfl⟩⟩
    exact IsConnected.union ⟨_,⟨_,g⟩,⟨_,rfl⟩⟩
      (isConnected_range (hem_continuous _)) (isConnected_range (hem_continuous _))
  exact Three.round.surjective.connectedSpace Three.round.continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set Ball}
variable (C : TangleCover X A) (D : TangleCover Y B)

include C in
theorem TangleCover.boundary_iff (p : Boundary) : pt 1 p ∈ A ↔ p ∈ corners := by
  obtain ⟨t,rfl⟩ := forget_onto p
  rw [← C.over,C.branch.fixed,C.equivariant,C.embedding.injective.eq_iff,four_marks]

include C in
theorem TangleCover.nonempty : A.Nonempty :=
  ⟨_,(C.boundary_iff (mark (false,false))).mpr
    ((marked_iff _).mpr ⟨_,rfl⟩)⟩

include C in
theorem TangleCover.connected [CompactSpace X] : ConnectedSpace X := by
  have := ball_connected
  exact C.branch.connected C.nonempty

theorem filling_connected [CompactSpace X] [CompactSpace Y] :
    ConnectedSpace (filling C D).Space := by
  have := round_connected
  apply (round_cover C D).connected
  obtain ⟨x,a⟩ := C.nonempty
  exact ⟨_,⟨_,Or.inl ⟨x,a,rfl⟩,rfl⟩⟩

end Jones.Arborescent.Pillow.Geometry.Branched
