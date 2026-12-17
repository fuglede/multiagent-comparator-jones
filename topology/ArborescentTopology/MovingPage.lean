import ArborescentTopology.PageClearance

/-!
# Finite configurations in the interior of a closed disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} [Fintype N] {f g : N → Plane} {r : ℝ}

namespace Clear

variable (h : Clear r f) (k : ∀ i, dist (g i) (f i) < r)
include h

theorem fixed {x : Plane} (v : 1 ≤ SumBall.norm x) : slide r f g x = x :=
  slide_out fun i => le_of_not_gt fun a => v.not_gt (interior_dist (h.room i) a)

include k

theorem preserves (x : Plane) (u : SumBall.norm x ≤ 1) : SumBall.norm (slide r f g x) ≤ 1 := by
  by_cases a : ∃ i, dist x (f i) < r
  · obtain ⟨i,a⟩ := a
    exact (interior_dist (h.room i) ((h.inside k x i).mpr a)).le
  rwa [slide_out (fun i => le_of_not_gt (not_exists.mp a i))]

def move (d : Diamond) : Diamond :=
  ⟨slide r f g d.val,by
    have := h.preserves k _ (norm_bounds d).2
    unfold SumBall.norm at this
    linarith⟩

theorem move_bijective : Function.Bijective (h.move k) := by
  constructor
  · intro x y e
    exact Subtype.ext ((h.bijective k).1 (congrArg Subtype.val e))
  intro y
  obtain ⟨x,e⟩ := (h.bijective k).2 y.val
  have v : |x.1| + 2 * |x.2| ≤ 2 := by
    by_contra! a
    rw [h.fixed (by unfold SumBall.norm;linarith : 1 ≤ SumBall.norm x)] at e
    exact a.not_ge (e.symm ▸ y.prop)
  exact ⟨⟨x,v⟩,Subtype.ext e⟩

theorem move_rim {d : Diamond} (a : SumBall.norm d.val = 1) : h.move k d = d :=
  Subtype.ext (h.fixed a.ge)

theorem rim_move (d : Diamond) : SumBall.norm (h.move k d).val = 1 ↔ SumBall.norm d.val = 1 := by
  constructor
  · intro a
    rwa [h.move_bijective k |>.1 (h.move_rim k a)] at a
  intro a
  rwa [h.move_rim k a]

end Clear

variable {a b : I → N → Plane}

theorem Tracks.continuous_move (c : Tracks a) (d : Tracks b)
    (u : ∀ t, Clear r (a t)) (v : ∀ t i, dist (b t i) (a t i) < r) :
    Continuous (fun z : I × Diamond => (u z.1).move (v z.1) z.2) := by
  apply Continuous.subtype_mk
  apply continuous_snd.subtype_val.add
  apply continuous_finsetSum
  intro i _
  have g := (c.cont i).comp (continuous_fst (Y := Diamond))
  have p := (d.cont i).comp (continuous_fst (Y := Diamond))
  exact (((continuous_const.sub (continuous_snd.subtype_val.dist g)).max
    continuous_const).div_const r).smul (p.sub g)

end Jones.Arborescent.Pillow.Geometry.Weave
