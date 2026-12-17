import ArborescentTopology.WallChart

/-!
# Reducing irreducibility of the example covers to enclosure in a torus disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Branched Direct Charts Raw Examples

attribute [local instance] Branched.two_pos

def InDisk (K : Set Torus) :=
  ∃ j : Plane → Torus, IsOpenEmbedding j ∧ K ⊆ j '' unit

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {b : Boundary → W} {n p : ℕ} {r : W → RoundThree} {τ : W → W}

theorem family_disk_side (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Standard τ)
    (s : ∀ K, Planar K → InDisk K)
    {L : Set W} (h : Side b L) (t : IsEmbedding b) [SimplyConnectedSpace L] :
    ∃ g : L ≃ₜ Ball, ∀ z, g (rimOf h.inside z) = Ball.pt 1 z := by
  let x := FamilyPoly.input n p
  let P := splice x partner
  obtain ⟨e,l⟩ := family_planar_side a k d j h t
  obtain ⟨u,v,z⟩ := s _ l
  obtain ⟨_,_,_,⟨E⟩⟩ := left_data (inputs a k)
  obtain ⟨_,_,_,⟨G⟩⟩ := right_data
  obtain ⟨A⟩ := (bordered x).collar
  obtain ⟨B⟩ := (bordered partner).collar
  obtain ⟨f,m⟩ := exterior_contact A E v
  obtain ⟨g,y⟩ := exterior_contact (retag B seam) (retagExterior G seam) v
  have c : Joint P.l P.r (e ∘ P.left) (e ∘ P.right) :=
    ⟨e.isEmbedding.comp P.left_embedding,e.isEmbedding.comp P.right_embedding,
      fun _ _ => e.injective.eq_iff.trans P.meet⟩
  apply contact_chart h m y c _ z
  intro w
  obtain ⟨q,rfl⟩ := e.surjective w
  rcases P.sides q with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

theorem family_disk (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Standard τ)
    (s : ∀ K, Planar K → InDisk K) : Irreducible W := by
  intro b t
  obtain ⟨L,h,z⟩ := family_side a k d j t
  obtain ⟨f,w⟩ := family_disk_side a k d j s h t.embedding
  obtain ⟨g,u,_⟩ := h.fills f w
  exact ⟨g,u⟩

end Jones.Arborescent.Pillow.Geometry.Brown
