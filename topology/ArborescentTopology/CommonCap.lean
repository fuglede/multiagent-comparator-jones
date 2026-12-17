import ArborescentTopology.BandLift

/-!
# Comparing a collared vertical closure with the standard two-ball model
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Extremal
attribute [local irreducible] Ball.pt hem

variable {A : Set Ball}

def hemi (i : Bool) : Ball → RoundThree := Three.round ∘ hem i

theorem hemi_embed (i : Bool) : IsEmbedding (hemi i) :=
  Three.round.isEmbedding.comp (hem_embedding i)

theorem hemi_eq {i j : Bool} {x y : Ball} :
    hemi i x = hemi j y ↔ x = y ∧ (i = j ∨ ∃ p, pt 1 p = x) :=
  Three.round.injective.eq_iff.trans hem_eq

theorem hemi_wall (p : Boundary) : hemi false (pt 1 p) = hemi true (pt 1 p) :=
  hemi_eq.mpr ⟨rfl,.inr ⟨_,rfl⟩⟩

theorem hemi_interior {x : Ball} (h : ¬∃ p, pt 1 p = x) :
    Set.range (hemi false) ∈ 𝓝 (hemi false x) := by
  have t : hemi false x ∉ Set.range (hemi true) := by
    rintro ⟨y,e⟩
    exact h ((hemi_eq.mp e.symm).2.resolve_left (by decide))
  have a := (isCompact_range (hemi_embed true).continuous).isClosed.isOpen_compl.mem_nhds t
  filter_upwards [a] with z d
  obtain ⟨⟨i,y⟩,e⟩ := stitch_onto (Three.round.symm z)
  have f : hemi i y = z := (congrArg Three.round e).trans (Three.round.apply_symm_apply _)
  cases i
  · exact ⟨y,f⟩
  exact False.elim (d ⟨_,f⟩)

def other := Ball.coneMap reflect '' Screen.vertical

theorem other_collared : Collared other := by
  have r : reflect '' corners = corners := by
    change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
    rw [← corners_lines, reflected_lines]
    rfl
  exact (placed_collared Redraw.infinity).cone reflect r

theorem cap_union (A : Set Ball) :
    closeCap A = hemi false '' A ∪ hemi true '' other := by
  unfold closeCap Screen.capClose numerator Three.link hemi other
  rw [Set.image_union,Set.image_image,Set.image_image]
  rfl

theorem hemi_mem (a : Collared A) (x : Ball) : hemi false x ∈ closeCap A ↔ x ∈ A := by
  rw [cap_union]
  refine ⟨?_,fun h => .inl ⟨x,h,rfl⟩⟩
  rintro (⟨y,h,e⟩|⟨y,h,e⟩)
  · rwa [← (hemi_embed _).injective e]
  obtain ⟨rfl,t⟩ := hemi_eq.mp e.symm
  obtain ⟨p,rfl⟩ := t.resolve_left (by decide)
  exact (a.boundary p).mpr ((other_collared.boundary p).mp h)

theorem common_cap (a : Collared A) :
    ∃ U : Set RoundThree, IsOpen U ∧ (∀ z, hemi true z ∈ U) ∧
      ∀ z ∈ U, z ∈ closeCap flat ↔ z ∈ closeCap A := by
  obtain ⟨K,h,m,v⟩ := a
  refine ⟨(hemi false '' K)ᶜ,((hemi_embed false).continuous.isClosedMap K h).isOpen_compl,?_,?_⟩
  · rintro z ⟨x,k,e⟩
    obtain ⟨p,rfl⟩ := (hemi_eq.mp e).2.resolve_left (by decide)
    exact m p k
  intro z t
  rw [cap_union,cap_union]
  apply or_congr_left
  constructor
  · rintro ⟨x,k,rfl⟩
    exact ⟨x,(v x (fun l => t ⟨x,l,rfl⟩)).mpr k,rfl⟩
  rintro ⟨x,k,rfl⟩
  exact ⟨x,(v x (fun l => t ⟨x,l,rfl⟩)).mp k,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
