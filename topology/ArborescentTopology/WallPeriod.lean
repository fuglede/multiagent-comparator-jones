import ArborescentTopology.CollaredSide
import ArborescentTopology.SeparatedSphere
import ArborescentTopology.CutObstruction

/-!
# The jump across a bicollared sphere gives a period
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Periods

variable {W : Type} [TopologicalSpace W] {h : ℝ × Boundary → W}

def mid (h : ℝ × Boundary → W) (p : Boundary) := h (0,p)

def Bicollared (b : Boundary → W) :=
  ∃ h : ℝ × Boundary → W, IsOpenEmbedding h ∧ mid h = b

theorem mid_embedding [T2Space W] (v : IsOpenEmbedding h) : IsEmbedding (mid h) :=
  ((v.continuous.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    (fun _ _ d => congrArg Prod.snd (v.injective d))).isEmbedding

theorem mid_iff (v : IsOpenEmbedding h) (z) : h z ∈ Set.range (mid h) ↔ z.1 = 0 := by
  constructor
  · rintro ⟨p,e⟩
    exact (congrArg Prod.fst (v.injective e)).symm
  rintro e
  exact ⟨z.2,congrArg h (Prod.ext e.symm rfl)⟩

def color (z : ℝ × Boundary) : ℤ := if 0 < z.1 then 1 else 0

def tag (h : ℝ × Boundary → W) := Function.extend h color (fun _ => (0:ℤ))

open Classical in
def jump (h : ℝ × Boundary → W) : Cochain W ℤ :=
  fun x y => if x ∈ Set.range (mid h) then tag h y - tag h x else 0

theorem tag_apply (v : IsOpenEmbedding h) (z) : tag h (h z) = color z :=
  v.injective.extend_apply _ _ _

theorem jump_in (v : IsOpenEmbedding h) (z) : PotentialAt (jump h) (tag h) (h z) := by
  rw [PotentialAt,← v.map_nhds_eq,Filter.eventually_map]
  by_cases a : h z ∈ Set.range (mid h)
  · exact Eventually.of_forall fun _ => by rw [jump,ite_eq_left a]
  rw [mid_iff v] at a
  rcases lt_or_gt_of_ne a with l|l
  · filter_upwards [(isOpen_lt continuous_fst (continuous_const (y := (0:ℝ)))).mem_nhds l] with y d
    simp [jump,mid_iff v,l.ne,tag_apply v,color,not_lt.mpr l.le,not_lt.mpr (le_of_lt (show y.1 < 0 from d))]
  filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) continuous_fst).mem_nhds l] with y d
  simp [jump,mid_iff v,l.ne',tag_apply v,color,l,show 0 < y.1 from d]

theorem jump_closed [T2Space W] (v : IsOpenEmbedding h) : Closed (jump h) := by
  intro x
  by_cases a : x ∈ Set.range (mid h)
  · obtain ⟨p,rfl⟩ := a
    refine ⟨tag h,?_⟩
    filter_upwards [v.isOpen_range.mem_nhds (show mid h p ∈ Set.range h from ⟨_,rfl⟩)] with y d
    obtain ⟨z,rfl⟩ := d
    exact jump_in v z
  refine ⟨fun _ => 0,?_⟩
  have t := (isCompact_range (mid_embedding v).continuous).isClosed
  filter_upwards [t.isOpen_compl.mem_nhds a] with y d
  exact Eventually.of_forall fun _ => by rw [jump,ite_eq_right d,sub_self]

theorem wall_colors [T2Space W] (v : IsOpenEmbedding h) (a : Vanishing W) :
    ∃ f : W → ℤ, (∀ z, f (h z) = color z) ∧
      ∀ x ∉ Set.range (mid h), ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨g,k⟩ := a (jump_closed v)
  have := Comparison.boundary_simple
  let z : ℝ × Boundary := (0,mark (false,false))
  have p : Potential (pull (jump h) h) (tag h ∘ h) :=
    fun y => (jump_in v y).pullback v.continuous.continuousAt rfl
  refine ⟨fun x => g x - g (h z),?_,?_⟩
  · intro y
    have e := (k.pullback v.continuous).unique p z y
    simpa only [Function.comp_apply,tag_apply v,show color z = 0 by simp [z,color],sub_zero] using e
  intro x b
  filter_upwards [k x] with y d
  rw [jump,ite_eq_right b] at d
  rw [sub_eq_zero.mp d.symm]

end Jones.Arborescent.Pillow.Geometry.Brown
