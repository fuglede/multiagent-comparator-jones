import ArborescentTopology.TorusWord

/-!
# The boundary of the four-dimensional cross-polytope as a book of disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def length (v : Plane) := |v.1| + |v.2|

abbrev Shell := {v : Plane × Plane // length v.1 + length v.2 = 1}

def flatDisk (d : Diamond) : Plane := (d.val.1/2,d.val.2)

theorem flat_norm (d : Diamond) : length (flatDisk d) = SumBall.norm d.val := by
  simp only [length,flatDisk,SumBall.norm,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  ring

theorem flat_inj : Function.Injective flatDisk := by
  intro d e h
  obtain ⟨p,q⟩ := Prod.mk.inj h
  exact Subtype.ext (Prod.ext (by linarith : d.val.1 = e.val.1) q)

theorem flat_preimage (p : Plane) (h : length p ≤ 1) : ∃ d, flatDisk d = p := by
  refine ⟨⟨(2*p.1,p.2),?_⟩,Prod.ext (by dsimp only [flatDisk];ring) rfl⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold length at h
  linarith

theorem point_length (a : Angle) : length (point a) = 1 :=
  (flat_norm (rim a)).trans ((rim_boundary _).mpr ⟨_,rfl⟩)

def radial (r : ℝ) (a : Angle) : Plane := (r*(point a).1,r*(point a).2)

theorem radial_length {r : ℝ} (h : 0 ≤ r) (a : Angle) : length (radial r a) = r := by
  rw [length,radial]
  simp only [abs_mul,abs_of_nonneg h,← mul_add]
  exact (congrArg (r * ·) (point_length a)).trans (mul_one _)

theorem radial_preimage (p : Plane) (h : length p ≤ 1) : ∃ a, radial (length p) a = p := by
  obtain ⟨d,rfl⟩ := flat_preimage p h
  obtain ⟨⟨r,a⟩,rfl⟩ := Comparison.radialDisk_onto d
  rw [flat_norm,radial_norm]
  exact ⟨a,Prod.ext (by simp only [radial,point,flatDisk,Comparison.radialDisk,contract];ring) rfl⟩

theorem radial_eq {r : ℝ} {a b : Angle} :
    radial r a = radial r b ↔ r = 0 ∨ a = b := by
  by_cases k : r = 0
  · simp [k,radial]
  rw [or_iff_right k]
  constructor
  · intro h
    obtain ⟨l,u⟩ := Prod.mk.inj h
    exact point_inj (Prod.ext (mul_left_cancel₀ k l) (mul_left_cancel₀ k u))
  exact congrArg (radial r)

def leaf (a : Angle) (d : Diamond) : Shell :=
  ⟨(radial (1 - SumBall.norm d.val) a,flatDisk d),by
    rw [radial_length (sub_nonneg.mpr (norm_bounds d).2),flat_norm,sub_add_cancel]⟩

theorem leaf_cont : Continuous fun z : Angle × Diamond => leaf z.1 z.2 := by
  have n := continuous_const (y := (1:ℝ)) |>.sub
    (norm_continuous.comp (continuous_snd (X := Angle) (Y := Diamond)).subtype_val)
  have p := point_cont.comp (continuous_fst (Y := Diamond))
  exact (((n.mul p.fst).prodMk (n.mul p.snd)).prodMk
    ((continuous_snd.subtype_val.fst.div_const 2).prodMk continuous_snd.subtype_val.snd)).subtype_mk _

theorem leaf_eq {a b : Angle} {d e : Diamond} :
    leaf a d = leaf b e ↔ d = e ∧ (a = b ∨ SumBall.norm d.val = 1) := by
  rw [Subtype.ext_iff,leaf,leaf,Prod.mk.injEq,flat_inj.eq_iff]
  by_cases h : d = e
  · rw [← h,radial_eq,sub_eq_zero]
    tauto
  simp [h]

theorem leaf_onto (x : Shell) : ∃ a d, leaf a d = x := by
  have h := x.prop
  have v (p : Plane) : 0 ≤ length p := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨d,q⟩ := flat_preimage x.val.2 (by linarith [v x.val.1])
  obtain ⟨a,t⟩ := radial_preimage x.val.1 (by linarith [v x.val.2])
  have k : 1 - SumBall.norm d.val = length x.val.1 := by rw [← flat_norm,q];linarith
  exact ⟨a,d,Subtype.ext (Prod.ext (by rw [← k] at t;exact t) q)⟩

end Jones.Arborescent.Pillow.Geometry.Weave
