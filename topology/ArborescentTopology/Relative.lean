import ArborescentTopology.Ball
import ArborescentTopology.Slope
import ArborescentTopology.Rotation

/-!
# Isotopy of pushed-in tangles relative to the boundary of the ball

Place the boundary pattern at radius 1/2 and join the marks to radius
one by radial intervals. An angular isotopy with fixed marked values
can be tapered to the identity at the boundary without moving the
outer intervals of the tangle.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

namespace Isotopy

variable {X : Type} [TopologicalSpace X]

def inverse (H : Isotopy X) : Isotopy X where
  atTime t := (H.atTime t).symm
  forward := H.backward
  backward := H.forward

def compose (K H : Isotopy X) : Isotopy X where
  atTime t := (H.atTime t).trans (K.atTime t)
  forward := K.forward.comp (continuous_fst.prodMk H.forward)
  backward := H.backward.comp (continuous_fst.prodMk K.backward)

def constant (e : X ≃ₜ X) : Isotopy X where
  atTime _ := e
  forward := e.continuous.comp continuous_snd
  backward := e.symm.continuous.comp continuous_snd

end Isotopy

namespace Ball

/-- An ambient isotopy starting at the identity, fixing the entire
boundary pointwise throughout and carrying the first subset to the second. -/
def Relative (A B : Set Ball) : Prop :=
  ∃ H : Isotopy Ball, (∀ x, H.atTime 0 x = x) ∧ (∀ t p, H.atTime t (pt 1 p) = pt 1 p) ∧
    H.atTime 1 '' A = B

theorem Relative.symm {A B : Set Ball} (h : Relative A B) : Relative B A := by
  obtain ⟨H, e, f, rfl⟩ := h
  refine ⟨H.inverse, fun x => (H.atTime 0).symm_apply_eq.mpr (e x).symm,
    fun t p => (H.atTime t).symm_apply_eq.mpr (f t p).symm, ?_⟩
  change (H.atTime 1).symm '' _ = _
  rw [Set.image_image]
  simp

theorem Relative.trans {A B C : Set Ball} (h : Relative A B) (k : Relative B C) :
    Relative A C := by
  obtain ⟨H, e, f, rfl⟩ := h
  obtain ⟨K, d, g, rfl⟩ := k
  refine ⟨K.compose H, ?_, ?_, ?_⟩
  · intro x
    change K.atTime 0 (H.atTime 0 x) = _
    rw [e, d]
  · intro t p
    change K.atTime t (H.atTime t (pt 1 p)) = _
    rw [f, g]
  · exact (Set.image_image (K.atTime 1) (H.atTime 1) A).symm

theorem relative_from_family (H : Isotopy Ball)
    (h : ∀ t p, H.atTime t (pt 1 p) = H.atTime 0 (pt 1 p))
    (g : Boundary ≃ₜ Boundary) (a : ∀ p, H.atTime 0 (pt 1 p) = pt 1 (g p))
    (S : Set Ball) : Relative (H.atTime 0 '' S) (H.atTime 1 '' S) := by
  refine ⟨H.compose (.constant (H.atTime 0).symm), (H.atTime 0).apply_symm_apply, ?_, ?_⟩
  · intro t p
    obtain ⟨q, rfl⟩ := g.surjective p
    change H.atTime t ((H.atTime 0).symm (pt 1 (g q))) = _
    rw [← a q, Homeomorph.symm_apply_apply, h]
  · change (fun x => H.atTime 1 ((H.atTime 0).symm x)) '' _ = _
    rw [Set.image_image]
    simp

def push (A P : Set Boundary) : Set Ball :=
  (pt Patch.half '' A) ∪ {x | ∃ r : I, Patch.half ≤ r ∧ ∃ p ∈ P, pt r p = x}

def corners : Set Boundary := {p | Path.Corner p}

def flat : Set Ball := push (lines ⟨1, 0⟩) corners

def slope (d : V) : Set Ball := push (lines d) corners

def mapped (f : Boundary → Boundary) : Set Ball :=
  push (f '' lines ⟨1, 0⟩) (f '' corners)

theorem mapped_affine (g : M.Marking) (h : g.linearPart.det = 1) :
    mapped (onSphere g) = slope (g.linearPart.act ⟨1, 0⟩) := by
  rw [mapped, slope, affine_lines g h, corners, affine_corners g h]

theorem slope_sign {d e : V} (h : V.Projective d e) : slope d = slope e := by
  rw [slope, slope, lines_sign h]

def weight (r : I) : I :=
  ⟨Patch.amount r, le_min zero_le_one (by linarith [r.prop.2]), min_le_left _ _⟩

def time (t r : I) := t * weight r

theorem time_continuous : Continuous (fun z : I × I => time z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (Patch.amount_continuous.comp continuous_snd)

theorem time_inner (t : I) : time t Patch.half = t := by
  apply Subtype.ext
  change (t : ℝ) * Patch.amount Patch.half = _
  rw [Patch.amount_core le_rfl, mul_one]

theorem time_boundary (t : I) : time t 1 = 0 := by
  apply Subtype.ext
  change (t : ℝ) * Patch.amount 1 = 0
  norm_num [Patch.amount]

def tapered (H : Isotopy Boundary) : Isotopy Ball := extend H time time_continuous

attribute [local irreducible] pt act

theorem tapered_pt (H : Isotopy Boundary) (t r : I) (p : Boundary) :
    (tapered H).atTime t (pt r p) = pt r (H.atTime (time t r) p) :=
  act_pt (fun u => H.atTime (time t u)) _ _

theorem tapered_flat (H : Isotopy Boundary)
    (h : ∀ p ∈ corners, ∀ t, H.atTime t p = H.atTime 0 p) (t : I) :
    (tapered H).atTime t '' flat = mapped (H.atTime t) := by
  ext x
  constructor
  · rintro ⟨_, (⟨p, hp, rfl⟩ | ⟨r, hr, p, hp, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨p, hp, rfl⟩, by rw [tapered_pt, time_inner]⟩
    · exact Or.inr ⟨r, hr, _, ⟨p, hp, rfl⟩, by rw [tapered_pt, h p hp t, h p hp (time t r)]⟩
  · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨p, hp, rfl⟩, by rw [tapered_pt, time_inner]⟩
    · exact ⟨_, Or.inr ⟨r, hr, p, hp, rfl⟩, by rw [tapered_pt, h p hp t, h p hp (time t r)]⟩

theorem mapped_relative (H : Isotopy Boundary)
    (h : ∀ p ∈ corners, ∀ t, H.atTime t p = H.atTime 0 p) :
    Relative (mapped (H.atTime 0)) (mapped (H.atTime 1)) := by
  rw [← tapered_flat H h, ← tapered_flat H h]
  apply relative_from_family _ _ (H.atTime 0) _ flat
  · intro t p
    rw [tapered_pt, tapered_pt, time_boundary, time_boundary]
  · intro p
    rw [tapered_pt, time_boundary]

end Ball
end Jones.Arborescent.Pillow.Geometry
