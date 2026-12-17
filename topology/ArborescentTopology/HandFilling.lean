import ArborescentTopology.FibreExtension

/-!
# Undoing all exterior twists at the meridional filling for either hand
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples

theorem vertical_change {X : Type} [TopologicalSpace X] {i j : Torus → X}
    (E : Realization i verticalChart) (f : Torus ≃ₜ Torus)
    (a : ∀ t, i (f t) = j t) (u : ∀ t, (f t).1 = t.1) :
    ∃ F : Realization j verticalChart, F.knot = E.knot := by
  let g := verticalChart.symm.trans (f.trans verticalChart)
  have h (t) : (g t).2 = (Homeomorph.refl Angle) t.2 := by
    obtain ⟨z,rfl⟩ := verticalChart.surjective t
    change (verticalChart (f (verticalChart.symm (verticalChart z)))).2 = (verticalChart z).2
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨⟨v,w⟩,rfl⟩ := wrap_quotient.surjective z
    have d : f (phase v,phase w) = (phase v,(f (phase v,phase w)).2) := Prod.ext (u _) rfl
    change (verticalChart (f (phase v,phase w))).2 = (verticalChart (phase v,phase w)).2
    rw [d,vertical_chart,vertical_chart]
  obtain ⟨m,r,s⟩ := extend_fibre _ _ h
  refine E.change f m a ?_ (fun z => ⟨_,s z⟩) (fun z => ⟨z,s z⟩)
  intro z
  rw [r]
  change _ = wall (verticalChart (f (verticalChart.symm (verticalChart z))))
  rw [Homeomorph.symm_apply_apply]

theorem unshift {A : Set Ball} {U : Piece A} (k : ℤ)
    (E : Realization (U.mark (M.twist k) ⟨0,0⟩ (Redraw.twist_det k)).cover.port verticalChart) :
    ∃ F : Realization U.cover.port verticalChart, F.knot = E.knot := by
  let g : M.Marking := ⟨M.twist k,⟨0,0⟩⟩
  let f := rechart g (Redraw.twist_det k)
  refine vertical_change E f (fun t => congrArg U.cover.port (f.symm_apply_apply t)) ?_
  intro t
  obtain ⟨z,rfl⟩ := wrap_quotient.surjective t
  change (lift g (wrap z)).1 = _
  rw [lift_wrap]
  simp [g,M.twist,wrap,affine,shift,linear]

theorem untwist (b : Bool) (x : Expr) (n : ℕ)
    (E : Realization (piece (twists b n x)).cover.port verticalChart) :
    ∃ F : Realization (piece x).cover.port verticalChart, F.knot = E.knot := by
  induction n with
  | zero => exact ⟨E,rfl⟩
  | succ n ih =>
    have t : ∃ T : Realization (piece (twists b n x)).cover.port verticalChart, T.knot = E.knot := by
      cases b
      · exact unshift (U := piece (twists false n x)) 1 E
      exact unshift (U := piece (twists true n x)) (-1) E
    obtain ⟨T,e⟩ := t
    obtain ⟨F,u⟩ := ih T
    exact ⟨F,u.trans e⟩

theorem unturn (x : Expr) (E : Realization (piece x.turn).cover.port verticalChart) :
    ∃ F : Realization (piece x).cover.port (Homeomorph.refl _), F.knot = E.knot := by
  refine fibre_chart E quarter (fun t => congrArg (piece x).cover.port (quarter.symm_apply_apply t))
    (Homeomorph.addRight (phase (-1))) ?_
  intro t
  obtain ⟨⟨u,v⟩,rfl⟩ := wrap_quotient.surjective t
  have e : quarter (phase u,phase v) = (phase v,phase (1-u)) := by
    change lift ⟨M.turn,⟨0,1⟩⟩ (wrap (u,v)) = wrap (v,1-u)
    rw [lift_wrap]
    apply congrArg wrap
    simp [affine,shift,linear,M.turn]
    ring
  change (verticalChart (quarter (phase u,phase v))).2 = phase v + phase (-1)
  rw [e,vertical_chart]
  rfl

theorem unturn_three (x : Expr) (E : Realization (piece (turn3 x)).cover.port verticalChart) :
    ∃ F : Realization (piece x).cover.port (Homeomorph.refl _), F.knot = E.knot := by
  refine fibre_chart E rotateThree (turn_chart x) (Homeomorph.neg Angle) ?_
  intro t
  obtain ⟨⟨u,v⟩,rfl⟩ := wrap_quotient.surjective t
  change (verticalChart (rotateThree (phase u,phase v))).2 = -phase v
  rw [turn_three,vertical_chart,show 1-v-1 = -v by ring]
  rfl

def firstBox : Bool → Expr
  | false => Examples.left
  | true => turn3 (twists true 2 .flat)

def secondBox : Bool → Expr
  | false => Examples.right
  | true => .turn (twists false 3 .flat)

def pairBox (b : Bool) := Expr.sum (firstBox b) (secondBox b)

theorem hand_chart (b : Bool) (E : Realization (piece (hand b)).cover.port verticalChart) :
    ∃ F : Realization (piece (pairBox b)).cover.port (Homeomorph.refl _), F.knot = E.knot := by
  cases b
  · obtain ⟨T,e⟩ := untwist true (turn3 (pairBox false)) 6 E
    obtain ⟨F,h⟩ := unturn_three (pairBox false) T
    exact ⟨F,h.trans e⟩
  obtain ⟨T,e⟩ := untwist false (pairBox true).turn 6 E
  obtain ⟨F,h⟩ := unturn (pairBox true) T
  exact ⟨F,h.trans e⟩

end Jones.Arborescent.Pillow.Geometry.Direct
