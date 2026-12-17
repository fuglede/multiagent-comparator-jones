import ArborescentTopology.PantsDisk

/-!
# The annular gluing of two torus collars is a pair of pants times a circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

/-- A closed disk with the interiors of the two embedded disks removed. -/
def remains (d : Diamond) :=
  ∀ (i : Bool) (x : Diamond), hole i x = d → SumBall.norm x.val = 1

abbrev Pants := {d : Diamond // remains d}

theorem remains_iff (i : Bool) (x : Diamond) :
    remains (patch i x) ↔ 1/2 ≤ SumBall.norm x.val := by
  constructor
  · intro h
    by_contra! a
    let d : Diamond := ⟨(2*x.val.1,2*x.val.2),by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      unfold SumBall.norm at a
      linarith⟩
    have e : contract half d = x := by
      apply Subtype.ext
      simp [d,contract,half]
    have k := h i d (by rw [hole,e])
    have b := hole_norm d
    rw [k,e] at b
    linarith
  intro h j y a
  unfold hole at a
  by_cases k : j = i
  · subst j
    rw [← (patch_embedding i).injective a,hole_norm] at h
    linarith [(norm_bounds y).2]
  have z := (patch_cross a k).1
  rw [hole_norm] at z
  linarith [(norm_bounds y).2]

theorem band_iff (u : Solid) : u ∈ Set.range bandPoint ↔ 1/2 ≤ SumBall.norm u.1.val := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [band_norm]
    linarith [v.1.prop.1]
  intro a
  rcases a.eq_or_lt with k|k
  · let d : Diamond := ⟨(2*u.1.val.1,2*u.1.val.2),by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      unfold SumBall.norm at k
      linarith⟩
    have t : SumBall.norm d.val = 1 := by
      simp only [d,SumBall.norm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      unfold SumBall.norm at k
      linarith
    obtain ⟨a,p⟩ := (rim_boundary d).mp t
    refine ⟨(0,a,u.2),Prod.ext (Subtype.ext ?_) rfl⟩
    simp [bandPoint,p,d,contract,SumBall.scale,bit]
  exact outer_shell u k

theorem pattern_range (u : Solid) : u ∈ Set.range pattern ↔ remains u.1 := by
  constructor
  · rintro ⟨v,rfl⟩
    rcases annular.bands.sides v with ⟨x,rfl⟩|⟨x,rfl⟩
    · change remains (part false (bandPoint x)).1
      rw [show bandPoint x = ((bandPoint x).1,(bandPoint x).2) from rfl,part_product]
      exact (remains_iff ..).mpr ((band_iff _).mp ⟨x,rfl⟩)
    change remains (part true (bandPoint x)).1
    rw [show bandPoint x = ((bandPoint x).1,(bandPoint x).2) from rfl,part_product]
    exact (remains_iff ..).mpr ((band_iff _).mp ⟨x,rfl⟩)
  intro h
  obtain ⟨i,⟨x,a⟩,rfl⟩ := part_onto u
  rw [part_product] at h
  obtain ⟨z,k⟩ := (band_iff (x,a)).mpr ((remains_iff i x).mp h)
  cases i
  · exact ⟨annular.bands.left z,congrArg (part false) k⟩
  exact ⟨annular.bands.right z,congrArg (part true) k⟩

abbrev Product := Pants × Angle

def includeBase (u : Product) : Solid := (u.1.val,u.2)

theorem include_embedding : IsEmbedding includeBase :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.id

def toProduct (v : AnnulusBand) : Product :=
  (⟨(pattern v).1,(pattern_range _).mp ⟨v,rfl⟩⟩,(pattern v).2)

theorem product_bijective : Function.Bijective toProduct := by
  constructor
  · intro x y h
    exact pattern_embedding.injective (congrArg includeBase h)
  intro v
  obtain ⟨w,e⟩ := (pattern_range (includeBase v)).mpr v.1.prop
  exact ⟨w,include_embedding.injective e⟩

def product : AnnulusBand ≃ₜ Product :=
  let c : Continuous toProduct := include_embedding.continuous_iff.mpr pattern_embedding.continuous
  (Equiv.ofBijective _ product_bijective).toHomeomorphOfContinuousClosed c c.isClosedMap

theorem product_eq (v) : includeBase (product v) = pattern v := rfl

end Jones.Arborescent.Pillow.Geometry.Graph
