import ArborescentTopology.Minimum

/-!
# Erasing either unknotted side of a vertical cut
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Three Resolution

attribute [local irreducible] Ball.pt wedge hem Three.round

def vertical := slope ⟨0,1⟩

theorem vertical_mirror : mirror '' vertical = vertical := mirror_basic true

theorem mirror_mirror (A : Set Ball) : mirror '' (mirror '' A) = A := by
  simp only [Set.image_image, mirror_twice, Set.image_id']

def reverseT (x : Model) : Model :=
  ⟨(x.val.1,-x.val.2), by
    change gauge x.val.1 + |-x.val.2| = 1
    rw [abs_neg]
    exact x.prop⟩

def reversed : Model ≃ₜ Model where
  toFun := reverseT
  invFun := reverseT
  left_inv x := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv x := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := by unfold reverseT; fun_prop
  continuous_invFun := by unfold reverseT; fun_prop

theorem reversed_hem (i : Bool) (x : Ball) : reversed (hem i x) = hem (!i) x := by
  obtain ⟨⟨t,p⟩, rfl⟩ := pt_onto x
  rw [hem_pt, hem_pt]
  apply Subtype.ext
  change (reverseT _).val = _
  cases i <;> simp [reverseT, cone]

theorem reversed_link (A B : Set Ball) : reversed '' link A B = link B A := by
  simp only [link, Set.image_union, Set.image_image, reversed_hem, Bool.not_false, Bool.not_true,
    Set.union_comm]

def capClose (A : Set Ball) := numerator A vertical

theorem reversed_cap (A : Set Ball) : Ambient (reversed '' capClose A) (capClose (mirror '' A)) := by
  have e : reversed '' capClose A = numerator vertical (mirror '' A) := by
    change reversed '' link A (mirror '' vertical) = link vertical (mirror '' (mirror '' A))
    rw [vertical_mirror, mirror_mirror, reversed_link]
  rw [e]
  exact numerator_swap _ _

theorem image_inverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) : e.symm '' (e '' A) = A := by
  simp only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id']

theorem in_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (x : Y) : x ∈ e '' A ↔ e.symm x ∈ A := by
  constructor
  · rintro ⟨_, a, rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  · exact fun a => ⟨_, a, e.apply_symm_apply x⟩

theorem unknot_mirror {A : Set Ball} (h : Unknotted (Three.round '' capClose A)) :
    Unknotted (Three.round '' capClose (mirror '' A)) := by
  have a : Three.round.symm '' Equator = Equator := by
    ext x
    rw [in_image, Homeomorph.symm_symm, round_equator]
  have b : reversed '' Equator = Equator := by
    ext x
    rw [in_image]
    change (x.val.1.2 = 0 ∧ -x.val.2 = 0) ↔ x.val.1.2 = 0 ∧ x.val.2 = 0
    simp
  have k := Ambient.transport h Three.round.symm
  rw [a, image_inverse] at k
  have t := k.transport reversed
  rw [b] at t
  have d := ((reversed_cap A).symm.trans t).transport Three.round
  have e := image_inverse Three.round.symm (Equator (m := euclidean))
  rw [Homeomorph.symm_symm] at e
  rw [← a, e] at d
  exact d

theorem erase_right (A : Set Ball) {B : Set Ball} (c : Collared B)
    (h : Unknotted (Three.round '' capClose B)) :
    Ambient (capClose (join A B)) (capClose A) :=
  replace_arc A B (straight_arc (long_ends c) (((cap_link B).symm.transport Three.round).trans h))

theorem erase_left {A : Set Ball} (B : Set Ball) (c : Collared A)
    (h : Unknotted (Three.round '' capClose A)) :
    Ambient (capClose (join A B)) (capClose B) := by
  have r : reflect '' corners = corners := by
    change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
    rw [← corners_lines, reflected_lines]
    rfl
  have a := erase_right (mirror '' B) (c.cone reflect r) (unknot_mirror h)
  have f := (reversed_cap (join A B)).symm
  rw [mirror_join] at f
  have b := (f.symm.trans (a.trans (reversed_cap B).symm)).transport reversed.symm
  rw [image_inverse, image_inverse] at b
  exact b

end Jones.Arborescent.Pillow.Geometry.Screen
