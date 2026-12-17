import ArborescentTopology.MergeRooms

/-!
# Retaining the complementary closed interval of a cut circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {V J L : Set Boundary}

variable {α : Type} {a b c d t : ℝ} {z : Angle}

def gap (a b : ℝ) := phase '' Set.Ioo a b

def keep (a b : ℝ) (s : I) := b + s.val * (a + 2 - b)

theorem keep_cont (a b) : Continuous (keep a b) := by unfold keep;fun_prop

theorem keep_range (h : b < a+2) : Set.range (keep a b) = Set.Icc b (a+2) := by
  ext r
  constructor
  · rintro ⟨s,rfl⟩
    unfold keep
    exact ⟨le_add_of_nonneg_right (mul_nonneg s.prop.1 (sub_nonneg.mpr h.le)),
      by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h.le) s.prop.2]⟩
  rintro ⟨l,u⟩
  have v := sub_pos.mpr h
  refine ⟨⟨(r-b)/(a+2-b),div_nonneg (sub_nonneg.mpr l) v.le,
    (div_le_one v).mpr (by linarith)⟩,?_⟩
  change b + (r-b)/(a+2-b)*(a+2-b) = r
  rw [div_mul_cancel₀ _ v.ne',add_sub_cancel]

theorem keep_inj (h : a < b) (k : b < a+2) : Function.Injective (phase ∘ keep a b) := by
  have d (s) : keep a b s ∈ Set.Ico b (b+2) :=
    Set.Icc_subset_Ico le_rfl (by linarith)
      ((keep_range k).subset (Set.mem_range_self s))
  intro s t e
  have m := (AddCircle.coe_eq_coe_iff_of_mem_Ico (d s) (d t)).mp e
  exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr k).ne' (add_left_cancel m))

theorem gap_compl (k : b < a+2) :
    (gap a b)ᶜ = Set.range (phase ∘ keep a b) := by
  rw [Set.range_comp,keep_range k]
  ext z
  constructor
  · intro l
    let x := AddCircle.equivIco (2:ℝ) a z
    have d : x.val ∈ Set.Ico a (a+2) := x.prop
    have e : phase x.val = z := AddCircle.coe_equivIco
    rcases d.1.eq_or_lt with m|m
    · exact ⟨a+2,⟨k.le,le_rfl⟩,(AddCircle.coe_add_period 2 a).trans (m.symm ▸ e)⟩
    exact ⟨x.val,⟨le_of_not_gt (fun r => l ⟨_,⟨m,r⟩,e⟩),d.2.le⟩,e⟩
  rintro ⟨x,⟨v,u⟩,rfl⟩ ⟨y,⟨w,r⟩,m⟩
  obtain ⟨i,e⟩ := phase_iff.mp m
  have g : (-1:ℝ) < i ∧ (i:ℝ) < 0 := by constructor <;> linarith
  have s : -1 < i ∧ i < 0 := by exact_mod_cast g
  omega

theorem gap_mem (u : a < t) (v : t < b) : phase t ∈ gap a b :=
  ⟨_,⟨u,v⟩,rfl⟩

theorem gap_inj (k : b ≤ a+2) : Set.InjOn phase (Set.Ioo a b) := by
  have e : Set.Ioo a b ⊆ Set.Ico a (a+2) := fun _ h => ⟨h.1.le,h.2.trans_le k⟩
  exact fun _ u _ v h => (AddCircle.coe_eq_coe_iff_of_mem_Ico (e u) (e v)).mp h

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
