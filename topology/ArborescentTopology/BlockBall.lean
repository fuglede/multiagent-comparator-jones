import ArborescentTopology.BlockGauge

/-!
# A homeomorphism of the cylinder pair with the round ball and a diameter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Patch
theorem radius_sq (x : Space) : radius x ^ 2 = squares x := Real.sq_sqrt (squares_nonneg _)

theorem ball_radius (x : Ball) : radius x.val ≤ 1 := by
  nlinarith [radius_sq x.val,x.prop]

theorem expand_continuous : Continuous (fun x : Ball => expand x.val) := by
  apply Ball.pt_quotient.continuous_iff.mpr
  have a : ∀ p : Boundary, (sphere p).val ≠ 0 := by
    intro p h
    have e := (sphere p).prop
    rw [h] at e
    norm_num [squares] at e
  have t : Continuous (fun p : Boundary => expand (sphere p).val) := by
    have c := sphere.continuous.subtype_val
    have r : Continuous radius := by unfold radius squares; fun_prop
    exact ((r.comp c).div (box_cont.comp c) (fun p => (box_pos (a p)).ne')).smul c
  have e : (fun x : Ball => expand x.val) ∘ (fun z : I × Boundary => Ball.pt z.1 z.2) =
      fun z => z.1.val • expand (sphere z.2).val :=
    funext fun z => expand_smul z.1.prop.1 _
  rw [e]
  exact continuous_fst.subtype_val.smul (t.comp continuous_snd)

def toBlock (x : Ball) :=
  (box_range (x := expand x.val) (by rw [expand_size];exact ball_radius x)).choose

theorem toBlock_val (x : Ball) : centerBox (toBlock x) = expand x.val :=
  (box_range (x := expand x.val) (by rw [expand_size];exact ball_radius x)).choose_spec

theorem toBlock_continuous : Continuous toBlock := by
  apply centerBox_embedding.continuous_iff.mpr
  rw [show centerBox ∘ toBlock = _ from funext toBlock_val]
  exact expand_continuous

theorem toBlock_bijective : Function.Bijective toBlock := by
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← (inverse_expand x.val).1,← (inverse_expand y.val).1,← toBlock_val x,
      ← toBlock_val y,h]
  intro z
  have k : squares (shrink (centerBox z)) ≤ 1 := by
    rw [← radius_sq,shrink_radius]
    nlinarith [box_bound z,box_nonneg (centerBox z)]
  refine ⟨⟨_,k⟩,centerBox_embedding.injective ?_⟩
  rw [toBlock_val]
  exact (inverse_expand _).2

def blockBall : Ball ≃ₜ Block :=
  (Equiv.ofBijective toBlock toBlock_bijective).toHomeomorphOfContinuousClosed
    toBlock_continuous toBlock_continuous.isClosedMap

theorem ball_skin (x : Ball) : squares x.val = 1 ↔ Skin (blockBall x) := by
  rw [← box_skin]
  change _ ↔ boxSize (centerBox (toBlock x)) = 1
  rw [toBlock_val,expand_size,radius]
  exact ⟨fun h => by rw [h,Real.sqrt_one],fun h => by rw [← radius_sq];unfold radius;rw [h,one_pow]⟩

theorem ball_axis (x : Ball) : (blockBall x) ∈ Set.range axis ↔ x.val.1 = 0 := by
  have e : (blockBall x) ∈ Set.range axis ↔ (expand x.val).1 = 0 := by
    rw [← toBlock_val x]
    change toBlock x ∈ Set.range axis ↔ (toBlock x).1.val = 0
    constructor
    · rintro ⟨_,h⟩
      rw [← h];rfl
    intro h
    exact ⟨_,Prod.ext (Subtype.ext h.symm) rfl⟩
  rw [e]
  by_cases q : x.val = 0
  · simp [q,expand]
  change (radius x.val / boxSize x.val) • x.val.1 = (0:Plane) ↔ _
  rw [smul_eq_zero]
  simp [(div_pos (radius_nonzero q) (box_pos q)).ne']

def shellRound : Round ≃ₜ Shell :=
  let f : Round → Ball := fun x => ⟨x.val,x.prop.le⟩
  let k : IsEmbedding f := by
    exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      (continuous_subtype_val (p := fun x => squares x ≤ 1)) IsEmbedding.subtypeVal
  let a := blockBall.isEmbedding.comp k
  let t : Set.range (blockBall ∘ f) = {z | Skin z} := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact (ball_skin (f p)).mp p.prop
    intro h
    obtain ⟨x,rfl⟩ := blockBall.surjective z
    exact ⟨⟨x.val,(ball_skin x).mpr h⟩,rfl⟩
  a.toHomeomorph.trans (Homeomorph.setCongr t)

end Jones.Arborescent.Pillow.Geometry.Direct
