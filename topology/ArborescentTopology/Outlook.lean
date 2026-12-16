import ArborescentTopology.Perspective

/-!
# Central projection from the round three-sphere onto the two faces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Three

attribute [local irreducible] Ball.pt wedge hem frame Three.round

def sheet (i : Bool) (p : Plane) : Space :=
  (squareMap.symm p, Disk.side i (gap p))

theorem sheet_injective (i : Bool) : Function.Injective (sheet i) :=
  fun _ _ h => squareMap.symm.injective (Prod.mk.inj h).1

def showAt (i : Bool) (x : Ball) := Three.round (hem i (frame x))

theorem showAt_continuous (i : Bool) : Continuous (showAt i) :=
  Three.round.continuous.comp ((hem_continuous i).comp frame.continuous)

theorem showAt_injective (i : Bool) : Function.Injective (showAt i) :=
  Three.round.injective.comp ((hem_embedding i).injective.comp frame.injective)

theorem defined (i : Bool) {x : Ball} (h : Thin x) :
    0 < gauge (dropHeight (showAt i x).val) :=
  avoid_poles _ (by rw [(hem_view ..).2, (frame_core h).2]; exact thin_alt h)

theorem showAt_view (i : Bool) {x : Ball} (h : Thin x) :
    view (showAt i x) = sheet i (xy x) := by
  let w := 1 - |alt x|
  have a : 0 < w := sub_pos.mpr (thin_alt h)
  let y := hem i (frame x)
  have f : squareMap y.val.1.1 = mult w (xy x) :=
    (hem_view i (frame x)).1.trans (frame_core h).1
  have g : gauge (dropHeight y.val) = w := by
    have e : gauge y.val.1 + |y.val.2| = 1 := y.prop
    have b : y.val.1.2 = alt x := (hem_view ..).2.trans (frame_core h).2
    unfold w
    simp only [dropHeight, gauge, b] at e ⊢
    linarith
  have k : y.val.2 = w * Disk.side i (gap (xy x)) := by
    rw [show y = _ from rfl, hem_roof, (frame_core h).2, (frame_core h).1]
    have b : gap (mult w (xy x)) - |alt x| = w * gap (xy x) := by
      have c := radius_mult a.le (xy x)
      rw [radius_eq, radius_eq] at c
      change gap (mult w (xy x)) - |alt x| = w * _
      linarith [show w = 1 - |alt x| from rfl]
    rw [b]
    cases i <;> simp [Disk.side]
  rw [showAt, view_round, g]
  apply Prod.ext
  · apply squareMap.injective
    change squareMap (w⁻¹*y.val.1.1.1, w⁻¹*y.val.1.1.2) = squareMap (squareMap.symm _)
    rw [Homeomorph.apply_symm_apply, square_times _ (inv_pos.mpr a).le y.val.1.1, f]
    simp only [mult, inv_mul_cancel_left₀ a.ne']
  · change w⁻¹ * y.val.2 = _
    rw [k, inv_mul_cancel_left₀ a.ne']
    rfl

theorem clean_close {A B : Set Ball} {n m : ℕ} (a : Regular A n) (b : Regular B m) :
    Clean view (showAt false '' A) (showAt true '' B) := by
  rintro _ ⟨x, i, rfl⟩ _ ⟨y, j, rfl⟩ e
  rw [showAt_view false (a.thin x i), showAt_view true (b.thin y j)] at e
  have q : xy x = xy y := squareMap.symm.injective (Prod.mk.inj e).1
  have k : gap (xy x) = -gap (xy y) := (Prod.mk.inj e).2
  rw [← q] at k
  have d : gap (xy x) = 0 := by linarith
  obtain rfl := edge_unique q d
  apply congrArg Three.round
  have c := bound x
  have t := abs_nonneg (alt x)
  obtain ⟨p, f⟩ := (rim x).mp (by linarith)
  rw [← f, frame_fixed, hem_eq]
  exact ⟨rfl, Or.inr ⟨_, rfl⟩⟩

end Jones.Arborescent.Pillow.Geometry.Screen
