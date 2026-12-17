import ArborescentTopology.SeriesSum

/-!
# The other side of the family splice has the same filling core as a single hand
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples

variable {X : Type} [TopologicalSpace X] {i j : Torus → X} {g h : Torus ≃ₜ Torus}

theorem Realization.change (E : Realization i g) (f : Torus ≃ₜ Torus) (m : Solid ≃ₜ Solid)
    (a : ∀ t, i (f t) = j t) (u : ∀ t, wall (g (f t)) = m (wall (h t)))
    (d : ∀ z, ∃ t, m (Periods.core z) = Periods.core t) (e : ∀ t, ∃ z, m (Periods.core z) = Periods.core t) :
    ∃ F : Realization j h, F.knot = E.knot := by
  suffices v : Graph.Joint j (wall ∘ h) E.outside (E.tube ∘ m) ∧
      Graph.Spans E.outside (E.tube ∘ m) by
    refine ⟨⟨_,_,v.1,v.2⟩,?_⟩
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,l⟩ := d z
      exact ⟨t,congrArg E.tube l.symm⟩
    rintro ⟨t,rfl⟩
    obtain ⟨z,l⟩ := e t
    exact ⟨z,congrArg E.tube l⟩
  refine ⟨⟨E.joint.left,E.joint.right.comp m.isEmbedding,?_⟩,?_⟩
  · intro x y
    rw [Function.comp_apply,E.joint.meet]
    constructor
    · rintro ⟨s,rfl,b⟩
      obtain ⟨t,rfl⟩ := f.surjective s
      exact ⟨t,a t,m.injective (b.trans (u t))⟩
    rintro ⟨t,rfl,rfl⟩
    exact ⟨f t,(a t).symm,(u t).symm⟩
  intro z
  rcases E.covers z with l|⟨y,rfl⟩
  · exact .inl l
  obtain ⟨r,rfl⟩ := m.surjective y
  exact .inr ⟨r,rfl⟩

def quarter := rechart ⟨M.turn,⟨0,1⟩⟩ (by decide)
def rotateThree := (quarter.trans quarter).trans quarter
def moveTube : Solid ≃ₜ Solid :=
  (Homeomorph.refl Diamond).prodCongr (Homeomorph.addRight (phase 1))

theorem turn_chart (x : Expr) (t : Torus) :
    (piece (turn3 x)).cover.port (rotateThree t) = (piece x).cover.port t := by
  change (piece x).cover.port
    (quarter.symm (quarter.symm (quarter.symm (quarter (quarter (quarter t)))))) = _
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

theorem turn_three (u v : ℝ) :
    rotateThree (phase u,phase v) = (phase (1-v),phase u) := by
  let g : M.Marking := ⟨M.turn,⟨0,1⟩⟩
  change lift g (lift g (lift g (wrap (u,v)))) = wrap (1-v,u)
  rw [lift_comp,lift_comp,lift_wrap]
  apply congrArg wrap
  simp [g,compose,M.mul,M.act,M.plus,M.turn,affine,shift,linear,sub_eq_add_neg]
  ring

theorem cap_turn (t : Torus) :
    wall (horizontalChart (rotateThree t)) = moveTube (wall (verticalChart t)) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := wrap_quotient.surjective t
  change wall (horizontalChart (rotateThree (phase u,phase v))) = _
  rw [turn_three,horizontal_chart,sub_sub_cancel]
  change _ = moveTube (wall (verticalChart (phase u,phase v)))
  rw [vertical_chart]
  have e : phase (u-1) + phase 1 = phase u := by
    change phase (u-1+1) = _
    rw [sub_add_cancel]
  exact Prod.ext rfl e.symm

theorem partner_core (x : Expr) (E : Realization (piece (turn3 x)).cover.port horizontalChart) :
    ∃ F : Realization (piece x).cover.port verticalChart, F.knot = E.knot := by
  refine Realization.change (i := (piece (turn3 x)).cover.port) (j := (piece x).cover.port)
    E rotateThree moveTube (turn_chart x) cap_turn (fun z => ⟨_,rfl⟩) ?_
  intro t
  exact ⟨t - phase 1,Prod.ext rfl (sub_add_cancel _ _)⟩

end Jones.Arborescent.Pillow.Geometry.Direct
