import ArborescentTopology.PillowDisks

/-!
# Separating the contact of a summand ball with the Conway sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Comparison Direct Ball SumBall Charts Graph Raw Examples
attribute [local instance] Branched.two_pos

def contactSet (i : Ball → RoundThree) :=
  (hemi false ∘ pt 1) ⁻¹' Set.range i

def SeparatedContact (i : Ball → RoundThree) :=
  ∃ (α : Type) (_ : Finite α) (j : α → Plane → Boundary), Grid.Disks (contactSet i) α j

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {A B : Set Ball} {n p : ℕ} {r : W → RoundThree} {τ : W → W}
    {K : Set RoundThree} {e : RoundThree ≃ₜ RoundThree}

theorem separate_contact [PathConnectedSpace W] (d : BranchMap r τ K) (j : Standard τ)
    (s : SimpleSide W) (l : C(Torus,W)) (v : Holonomy.Injects l.continuous)
    (z : ∀ t, r (l t) = hemi false (pt 1 (forget t)))
    (u : StandardNear A poles) (w : StandardNear B poles) (b : e '' halves A B = K) :
    ∃ i : Bool, SeparatedContact (e ∘ hemi i) := by
  have t := d.transport e.symm
  rw [← b,Screen.image_inverse] at t
  obtain ⟨_,⟨F⟩⟩ := bridge u w t j
  have g (i) [SimplyConnectedSpace (sideOf (e.symm ∘ r) i)] : SeparatedContact (e ∘ hemi i) := by
    have q := (lifted_side F t i).planar F.middle_embed (j.extension d) l v
    apply Grid.disks
    have a : forget ⁻¹' contactSet (e ∘ hemi i) = l ⁻¹' sideOf (e.symm ∘ r) i := by
      ext x
      change hemi false (pt 1 (forget x)) ∈ Set.range (e ∘ hemi i) ↔
        e.symm (r (l x)) ∈ Set.range (hemi i)
      rw [z,Set.range_comp,Screen.in_image]
    rwa [a]
  rcases s F.middle_embed (side_closed t false) (side_closed t true)
    (lifted_union _) (Set.ext (F.middle_iff t)) with h|h
  · exact ⟨false,g false⟩
  exact ⟨true,g true⟩

def family_pair (n p : ℕ) :=
  Three.round '' numerator (place (FamilyPoly.input n p)) (place partner)

theorem family_pair_move (n p : ℕ) : Ambient (family_pair n p) (Diagram.Series.knot n p) :=
  (numerator_relative (expanded _) (expanded _)).transport Three.round

theorem family_separated (a : 0 < n) (k : p ≤ n)
    (u : StandardNear A poles) (w : StandardNear B poles)
    (b : e '' halves A B = family_pair n p) :
    ∃ i : Bool, SeparatedContact (e ∘ hemi i) := by
  let x := FamilyPoly.input n p
  let P := splice x partner
  let C := (piece x).cover
  let D := (piece partner).cover
  let l : C(Torus,P.Space) := ⟨P.left ∘ P.l,P.left_continuous.comp P.a.continuous⟩
  have d := Branched.round_cover C D
  have j := (axial x).close (axial partner)
  obtain ⟨H,_,h⟩ := family_pair_move n p
  have t := d.transport (H.atTime 1)
  rw [← show family_pair n p = Three.round '' numerator _ _ from rfl,h] at t
  have := (family_manifold a k t j).1.paths
  refine separate_contact d j (family_sphere a k t j) l (splice_injections a k).2.2 ?_ u w b
  intro z
  change Three.round ((filling_match C D).map ((filling C D).left (C.port z))) = _
  rw [Match.map_left,C.over]
  rfl

end Jones.Arborescent.Pillow.Geometry.Brown
