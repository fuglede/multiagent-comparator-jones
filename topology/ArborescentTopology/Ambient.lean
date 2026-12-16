import ArborescentTopology.Rotation

/-!
# An ambient half twist of the sphere

Extend the motion by the identity across the rim. Joint continuity
follows by descending from two compact patches of the time cylinder.
Both senses of rotation are included.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

def embed (p : Diamond) : Boundary := (chart p).val

theorem embedded : IsEmbedding embed :=
  IsEmbedding.subtypeVal.comp chart.isEmbedding

open Classical in
def motion (s : ℝ) (p : Boundary) : Boundary :=
  if h : p ∈ region then embed (rotate s (chart.symm ⟨p, h⟩)) else p

attribute [local irreducible] rotate

theorem motion_inside (s : ℝ) (p : Diamond) :
    motion s (embed p) = embed (rotate s p) := by
  rw [motion, dite_eq_left (show embed p ∈ region from (chart p).prop)]
  exact congrArg (fun z => embed (rotate s z)) (chart.symm_apply_apply p)

theorem motion_outside (s : ℝ) {p : Boundary} (h : p ∉ region) : motion s p = p := by
  rw [motion, dite_eq_right h]

theorem in_patch {p : Boundary} (h : p ∈ region) : ∃ q, embed q = p :=
  ⟨chart.symm ⟨p, h⟩, congrArg Subtype.val (chart.apply_symm_apply ⟨p, h⟩)⟩

theorem motion_zero (p : Boundary) : motion 0 p = p := by
  by_cases h : p ∈ region
  · obtain ⟨q, rfl⟩ := in_patch h
    rw [motion_inside, rotate_zero]
  · exact motion_outside _ h

theorem motion_one (p : Boundary) : motion 1 p = shear p := by
  by_cases h : p ∈ region
  · obtain ⟨q, rfl⟩ := in_patch h
    rw [motion_inside]
    exact rotate_one q
  · rw [motion_outside _ h, supported p h]

theorem motion_add (s t : ℝ) (p : Boundary) :
    motion s (motion t p) = motion (s + t) p := by
  by_cases h : p ∈ region
  · obtain ⟨q, rfl⟩ := in_patch h
    rw [motion_inside, motion_inside, motion_inside, rotate_add]
  · rw [motion_outside t h, motion_outside s h, motion_outside _ h]

private def other (z : I × I) : Boundary :=
  proj ((z.1 : ℝ) / 3, 2 * (z.2 : ℝ) - 1)

private theorem other_continuous : Continuous other := by
  apply projection.continuous.comp
  fun_prop

private theorem fixed_other (s : ℝ) (z : I × I) : motion s (other z) = other z := by
  by_cases h : other z ∈ region
  · have a : Strip.interval ((z.1 : ℝ) / 3) :=
      ⟨by linarith [z.1.prop.1], by linarith [z.1.prop.2]⟩
    have e := (region_iff a (2 * (z.2 : ℝ) - 1)).mp h
    have k : column 1 = (z.1 : ℝ) / 3 := by unfold column; linarith [z.1.prop.2]
    have w : other z = embed (polar 1 (phase (2 * (z.2 : ℝ) - 1))) := by
      rw [polar_outer (by exact le_top), embed, ring_real]
      change _ = proj (column (1 : ℝ), _)
      rw [k]
      rfl
    rw [w, motion_inside, rotate_fixed]
  · exact motion_outside _ h

private def cover : (I × Diamond) ⊕ (I × I × I) → I × Boundary :=
  Sum.elim (Prod.map id embed) (Prod.map id other)

private theorem cover_onto : Function.Surjective cover := by
  rintro ⟨t, p⟩
  by_cases h : p ∈ region
  · obtain ⟨q, rfl⟩ := in_patch h
    exact ⟨.inl (t, q), rfl⟩
  obtain ⟨⟨u, v⟩, hu, rfl⟩ := Strip.onto periods p
  have b := not_le.mp (fun e => h ((region_iff hu v).mpr e))
  obtain ⟨k, l, w⟩ := period_reduce v
  let i : I := ⟨3 * u, by linarith [show 0 ≤ u from hu.1], b.le⟩
  let j : I := ⟨(v - 2 * k + 1) / 2, by constructor <;> linarith⟩
  refine ⟨.inr (t, i, j), Prod.ext rfl ?_⟩
  change proj ((3 * u) / 3, 2 * ((v - 2 * k + 1) / 2) - 1) = proj (u, v)
  convert vertical u v (-k) using 2
  simp only [Int.cast_neg, Prod.mk.injEq]
  constructor <;> ring

private theorem cover_quotient : IsQuotientMap cover := by
  let _ : CompactSpace Diamond := polygon_onto.compactSpace polygon_continuous
  exact .of_surjective_continuous cover_onto
    ((continuous_id.prodMap embedded.continuous).sumElim
      (continuous_id.prodMap other_continuous))

attribute [local irreducible] motion

theorem motion_continuous {f : I → ℝ} (h : Continuous f) :
    Continuous (fun z : I × Boundary => motion (f z.1) z.2) := by
  apply cover_quotient.continuous_iff.mpr
  rw [continuous_sum_dom]
  constructor
  · convert embedded.continuous.comp (rotate_continuous h) using 1
    funext z
    exact motion_inside _ _
  · convert other_continuous.comp (continuous_snd (X := I)) using 1
    funext z
    exact fixed_other _ _

theorem motion_slice (s : ℝ) : Continuous (motion s) :=
  (motion_continuous (f := fun _ => s) continuous_const).comp
    (show Continuous (fun p : Boundary => ((0 : I), p)) by fun_prop)

def ambient : Isotopy Boundary where
  atTime t := {
    toFun := motion t
    invFun := motion (-(t : ℝ))
    left_inv := fun p => by rw [motion_add, neg_add_cancel, motion_zero]
    right_inv := fun p => by rw [motion_add, add_neg_cancel, motion_zero]
    continuous_toFun := motion_slice t
    continuous_invFun := motion_slice (-(t : ℝ)) }
  forward := motion_continuous (f := fun t => t) continuous_subtype_val
  backward := motion_continuous (f := fun t => -(t : ℝ)) continuous_subtype_val.neg

theorem ambient_ends (p : Boundary) : ambient.atTime 0 p = p ∧
    ambient.atTime 1 p = Strip.twist periods false 1 p ∧
    (ambient.atTime 1).symm p = Strip.twist periods true 1 p := by
  refine ⟨motion_zero p, motion_one p, ?_⟩
  apply (ambient.atTime 1).symm_apply_eq.mpr
  change p = motion 1 _
  rw [motion_one]
  exact (Strip.reversible periods true 1 p).symm

end Jones.Arborescent.Pillow.Geometry.Patch
