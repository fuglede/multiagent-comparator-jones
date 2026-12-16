import ArborescentTopology.AnnularAxes

/-!
# The involution is locally a standard half-turn at every branch point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

theorem Axial.mark (p : Axial C) (g : M.Marking) (t : g.linearPart.det = 1) :
    Axial (C.marked g t) := by
  obtain ⟨F,u⟩ := p.collar
  let f : Band ≃ₜ Band := (Homeomorph.refl I).prodCongr (rechart g t).symm
  let G : Collar (C.marked g t).port :=
    ⟨F.put ∘ f,F.embed.comp f.isEmbedding,fun v => F.wall _,fun v => by
      rw [Set.range_comp,Set.range_eq_univ.mpr f.surjective,Set.image_univ]
      exact F.near _⟩
  refine ⟨⟨G,fun z => ?_⟩,?_⟩
  · have j : f (reflectBand z) = reflectBand (f z) := Prod.ext rfl (lift_neg (undoMark g) z.2)
    exact (congrArg F.put j).trans (u _)
  change ∀ x, x ∉ Set.range (C.port ∘ (rechart g t).symm) → C.deck x = x → Axis C.deck x
  rw [Set.range_comp,Set.range_eq_univ.mpr (rechart g t).symm.surjective,Set.image_univ]
  exact p.inside

theorem Axial.move {U : Piece A} (p : Axial U.cover) (h : Ball.Relative A B) :
    Axial (U.move h).cover := by
  obtain ⟨F,k⟩ := p.collar
  exact ⟨⟨F,k⟩,p.inside⟩

theorem diagram_axial (d : Diagram) : Axial (Piece.diagram d).cover := by
  induction d with
  | horizontal => exact standard_axial
  | vertical =>
    apply Axial.move (U := Piece.horizontal.mark M.turn ⟨0,0⟩ (by decide)) _ Piece.vertical_step
    exact standard_axial.mark _ _
  | tile b =>
    apply Axial.move (U := Piece.horizontal.mark _ ⟨0,0⟩ (Redraw.twist_det (exponent b)))
      _ (single_crossing b)
    exact standard_axial.mark _ _
  | turn d ih => exact ih.mark ⟨M.turn,⟨0,1⟩⟩ (by decide)
  | translate k d ih => exact ih.mark ⟨M.one,k⟩ (show M.one.det = 1 by decide)
  | sum d e ih jh => exact ih.sum jh

def Standard (τ : X → X) := ∀ x, τ x = x → Axis τ x

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

theorem Axial.close (p : Axial C) (q : Axial D) : Standard (filling_match C D).deck := by
  intro x h
  by_cases e : full.Surface C D x
  · obtain ⟨F,a⟩ := p.collar
    obtain ⟨G,b⟩ := q.collar
    have j : ∃ t, full.put F G (full.bands.left (atWall t)) = x := by
      rcases e with ⟨t,rfl⟩|⟨t,rfl⟩
      · exact ⟨t,congrArg (filling C D).left (F.wall t)⟩
      exact ⟨seam.symm t,(congrArg (filling C D).left (F.wall (seam.symm t))).trans
        ((filling_seam C D _).trans (congrArg ((filling C D).right ∘ D.port)
          (seam.apply_symm_apply t)))⟩
    obtain ⟨t,rfl⟩ := j
    let u := full.bands.left (atWall t)
    have m : ∀ z, full.put F G (Interface.mirror full_paired z) =
        (filling_match C D).deck (full.put F G z) :=
      Interface.mirror_put full_paired a b (filling_match C D).deck_left
        (filling_match C D).deck_right
    have d := (full.embedding F G).injective ((m u).trans h)
    have n : Set.range cylinder ∈ 𝓝 (cylinder u) := by
      have k : cylinder u = (t,0) := by change (t,((1:I):ℝ)-1) = _;simp
      rw [k]; exact cylinder_near _
    apply Axis.push (full.embedding F G) (full.near F G e) m
    apply Axis.pull cylinder_embedding n cylinder_mirror
    exact axis_torus _ ((cylinder_mirror u).symm.trans (congrArg cylinder d))
  exact Interface.away_fixed p q (filling_match C D).deck_left (filling_match C D).deck_right e h

theorem standard_cover {K : Set Three.RoundThree} (P : Diagram.Presentation K) :
    ClosedThree (closure P).Space ∧
    ∃ (p : (closure P).Space → Three.RoundThree) (τ : (closure P).Space → (closure P).Space),
      BranchMap p τ K ∧ IsCoveringMap (Kᶜ.restrictPreimage p) ∧ Standard τ := by
  obtain ⟨p,h,_⟩ := presented_cover (Piece.diagram P.left).cover (Piece.diagram P.right).cover
    P.realizes
  exact ⟨manifold P,p,_,h,h.complement,(diagram_axial P.left).close (diagram_axial P.right)⟩

end Jones.Arborescent.Pillow.Geometry.Charts
