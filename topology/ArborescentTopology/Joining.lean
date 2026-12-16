import ArborescentTopology.Slice

/-!
# Horizontal sum by gluing two embedded subballs along a disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

def scale (i : Bool) (t : I) : I :=
  ⟨((bit i : ℝ) + t) / 2, by constructor <;> linarith [(bit i).prop.1, (bit i).prop.2,
    t.prop.1, t.prop.2]⟩

theorem scale_continuous (i : Bool) : Continuous (scale i) := by
  apply Continuous.subtype_mk
  fun_prop

theorem scale_inj (i : Bool) : Function.Injective (scale i) := by
  intro s t h
  have e := congrArg Subtype.val h
  simp only [scale] at e
  exact Subtype.ext (by linarith)

theorem scale_meet (s t : I) : scale false s = scale true t ↔ s = 1 ∧ t = 0 := by
  simp only [scale, bit, Bool.false_eq_true, ite_false, ite_true, Subtype.ext_iff]
  change ((0 : ℝ) + s) / 2 = (1 + t) / 2 ↔ (s : ℝ) = 1 ∧ (t : ℝ) = 0
  constructor
  · intro h
    constructor <;> linarith [s.prop.2, t.prop.1]
  · rintro ⟨h, k⟩
    rw [h, k]
    norm_num

theorem scale_onto (s : I) : ∃ i t, scale i t = s := by
  have := s.prop.1
  have := s.prop.2
  rcases le_total (2 * (s : ℝ)) 1 with h | h
  · exact ⟨false, ⟨2 * (s : ℝ), by constructor <;> linarith⟩,
      Subtype.ext (by simp [scale, bit])⟩
  exact ⟨true, ⟨2 * (s : ℝ) - 1, by constructor <;> linarith⟩,
    Subtype.ext (by simp [scale, bit])⟩

private def pickSlice (x : Ball) := Function.surjInv slice_onto x

def embed (i : Bool) (x : Ball) := slice (scale i (pickSlice x).1) (pickSlice x).2

attribute [local irreducible] Ball.pt slice

theorem embed_slice (i : Bool) (t : I) (d : Diamond) :
    embed i (slice t d) = slice (scale i t) d := by
  have h := slice_eq.mp (show slice (pickSlice (slice t d)).1 (pickSlice (slice t d)).2 =
    slice t d from Function.rightInverse_surjInv slice_onto _)
  exact slice_eq.mpr ⟨h.1, h.2.imp_left (congrArg (scale i))⟩

theorem embed_embedding (i : Bool) : IsEmbedding (embed i) := by
  have c : Continuous (embed i) := by
    apply slice_quotient.continuous_iff.mpr
    simp only [Function.comp_def, embed_slice]
    have h := slice_continuous.comp (((scale_continuous i).comp
      (continuous_fst (Y := Diamond))).prodMk continuous_snd)
    exact h
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  obtain ⟨⟨t, e⟩, rfl⟩ := slice_onto y
  simp only [embed_slice, slice_eq, (scale_inj i).eq_iff, imp_self]

theorem embed_onto (x : Ball) : ∃ i y, embed i y = x := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  obtain ⟨i, t, rfl⟩ := scale_onto s
  exact ⟨i, slice t d, embed_slice _ _ _⟩

theorem embed_inner (i : Bool) (d : Diamond) :
    embed i (Ball.pt 1 (disk (!i) d)) = slice half d := by
  rw [← slice_end, embed_slice]
  have h : scale i (bit (!i)) = half := by cases i <;> ext <;> simp [scale, bit, half]
  rw [h]

theorem embed_outer (i : Bool) (d : Diamond) :
    embed i (Ball.pt 1 (disk i d)) = Ball.pt 1 (disk i d) := by
  rw [← slice_end, embed_slice]
  have h : scale i (bit i) = bit i := by cases i <;> ext <;> norm_num [scale, bit]
  rw [h]

theorem embed_meet (x y : Ball) : embed false x = embed true y ↔
    ∃ d, x = Ball.pt 1 (disk true d) ∧ y = Ball.pt 1 (disk false d) := by
  constructor
  · obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
    obtain ⟨⟨t, e⟩, rfl⟩ := slice_onto y
    rw [embed_slice, embed_slice, slice_eq, scale_meet]
    rintro ⟨rfl, ⟨rfl, rfl⟩ | h⟩
    · exact ⟨d, slice_end true d, slice_end false d⟩
    exact ⟨d, (slice_eq.mpr ⟨rfl, Or.inr h⟩).trans (slice_end true d),
      (slice_eq.mpr ⟨rfl, Or.inr h⟩).trans (slice_end false d)⟩
  · rintro ⟨d, rfl, rfl⟩
    exact (embed_inner false d).trans (embed_inner true d).symm

theorem seam_embedding : IsEmbedding (slice half) := by
  have h := slice_continuous.comp
    ((continuous_const (y := half)).prodMk (continuous_id (X := Diamond)))
  exact (h.isClosedEmbedding (fun _ _ k => (slice_eq.mp k).1)).isEmbedding

def join (A B : Set Ball) := embed false '' A ∪ embed true '' B

theorem ends (i b : Bool) :
    embed i (Ball.pt 1 (mark (i, b))) = Ball.pt 1 (mark (i, b)) ∧
    embed i (Ball.pt 1 (mark (!i, b))) = slice half (endpoint b) := by
  rw [← disk_mark, ← disk_mark (!i), embed_outer, embed_inner]
  exact ⟨rfl, rfl⟩

end Jones.Arborescent.Pillow.Geometry.SumBall
