import ArborescentTopology.Uncap

/-!
# Isolating a collared sphere between two arbitrary tangles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Extremal
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K : Set RoundThree}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {s : Y → RoundThree} {ρ : Y → Y}

theorem match_side (a : Collared A) (b : Collared B) (i : Bool) :
    ∃ U : Set RoundThree, IsOpen U ∧ (∀ p, hemi false (pt 1 p) ∈ U) ∧
      ∀ z ∈ U, z ∈ hemi i '' A ↔ z ∈ hemi i '' B := by
  obtain ⟨K,h,m,v⟩ := a
  obtain ⟨L,j,n,w⟩ := b
  refine ⟨(hemi i '' (K ∪ L))ᶜ,((hemi_embed i).continuous.isClosedMap _ (h.union j)).isOpen_compl,
    ?_,?_⟩
  · rintro p ⟨x,k,e⟩
    obtain rfl := (hemi_eq.mp e).1
    exact k.elim (m p) (n p)
  intro z t
  have H (x) (u : hemi i x = z) : x ∈ A ↔ x ∈ B :=
    (v x (fun y => t ⟨x,.inl y,u⟩)).trans (w x (fun y => t ⟨x,.inr y,u⟩)).symm
  exact ⟨fun ⟨x,k,e⟩ => ⟨x,(H x e).mp k,e⟩,fun ⟨x,k,e⟩ => ⟨x,(H x e).mpr k,e⟩⟩

theorem reflected_side (a : Collared A) : Collared (Ball.coneMap reflect '' A) := by
  apply a.cone
  change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
  rw [← corners_lines, reflected_lines]
  rfl

theorem link_pieces (A B : Set Ball) :
    Three.round '' numerator A B =
      hemi false '' A ∪ hemi true '' (Ball.coneMap reflect '' B) := by
  unfold numerator Three.link hemi
  rw [Set.image_union,Set.image_image,Set.image_image]
  rfl

theorem front_half (a : Collared A) (b : Collared B) (x : Ball) :
    hemi false x ∈ Three.round '' numerator A B ↔ x ∈ A := by
  rw [link_pieces]
  refine ⟨?_,fun h => .inl ⟨x,h,rfl⟩⟩
  rintro (⟨y,h,e⟩|⟨y,h,e⟩)
  · rwa [← (hemi_embed _).injective e]
  obtain ⟨rfl,t⟩ := hemi_eq.mp e.symm
  obtain ⟨p,rfl⟩ := t.resolve_left (by decide)
  exact (a.boundary p).mpr (((reflected_side b).boundary p).mp h)

theorem cut_sphere (a : Collared A) (b : Collared B)
    (m : Ambient K (Three.round '' numerator A B)) (d : BranchMap s ρ K)
    (j : Standard ρ) (l : LocalExtension Y) :
    ∃ U : Piece A, Axial U.cover ∧ LocalExtension U.X := by
  obtain ⟨H,_,e⟩ := m
  have f := d.transport (H.atTime 1)
  rw [e] at f
  obtain ⟨U,o,v,u⟩ := match_side collared_flat a false
  obtain ⟨V,p,t,w⟩ := match_side other_collared (reflected_side b) true
  apply cut_front (front_half a b) (o.inter p) (fun x => ⟨v x,t x⟩) _ f j l
  intro z h
  rw [cap_union,link_pieces]
  exact or_congr (u z h.1) (w z h.2)

end Jones.Arborescent.Pillow.Geometry.Comparison
