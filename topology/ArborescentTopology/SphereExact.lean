import ArborescentTopology.BranchCharts

/-!
# Exactness of additive cocycles on the round three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball
attribute [local irreducible] Ball.pt hem

variable {G : Type} [AddCommGroup G]

def shrink (z : I × Ball) : Ball :=
  ⟨times z.1 z.2.val,by
    rw [squares_times]
    exact (mul_le_of_le_one_right (sq_nonneg _) z.2.prop).trans (by
      nlinarith [z.1.prop.1,z.1.prop.2])⟩

theorem ball_exact {c : Cochain Ball G} (h : Closed c) : Exact c := by
  let f : C(I × Ball,Ball) := ⟨shrink,by unfold shrink times;fun_prop⟩
  have t := h.contract f ⟨((0,0),0),by norm_num [squares]⟩
    (fun y => Subtype.ext (by change times ((0:I):ℝ) y.val = _;simp [times]))
  have a : (fun y => f (1,y)) = id := by
    funext y
    exact Subtype.ext (by change times ((1:I):ℝ) y.val = _;simp [times])
  rw [a] at t
  exact t

theorem edge_embedding : IsEmbedding (pt 1) := by
  have c : Continuous (pt 1) := pt_continuous.comp (continuous_const.prodMk continuous_id)
  have a : Function.Injective (pt 1) := fun _ _ h =>
    (pt_eq.mp h).2.resolve_left one_ne_zero
  exact (c.isClosedEmbedding a).isEmbedding

def hemispheres : Ports Boundary Ball Ball := ⟨pt 1,pt 1,edge_embedding,edge_embedding⟩

def toModel : hemispheres.Space → Model :=
  hemispheres.combine (f := hem false) (g := hem true)
    (fun p => hem_eq.mpr ⟨rfl,.inr ⟨p,rfl⟩⟩)

theorem model_embedding : IsEmbedding toModel := by
  have c : Continuous toModel := hemispheres.continuous_combine _
    (hem_continuous false) (hem_continuous true)
  have e (x y) (h : hem false x = hem true y) : hemispheres.left x = hemispheres.right y := by
    obtain ⟨rfl,t⟩ := hem_eq.mp h
    obtain ⟨p,rfl⟩ := t.resolve_left (by decide)
    exact hemispheres.seam _
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro u v
  rcases hemispheres.sides u with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases hemispheres.sides v with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact fun h => congrArg hemispheres.left ((hem_embedding false).injective h)
  · exact e x y
  · exact fun h => (e y x h.symm).symm
  exact fun h => congrArg hemispheres.right ((hem_embedding true).injective h)

theorem model_onto : Function.Surjective toModel := by
  intro x
  obtain ⟨⟨i,y⟩,rfl⟩ := stitch_onto x
  cases i
  · exact ⟨hemispheres.left y,rfl⟩
  exact ⟨hemispheres.right y,rfl⟩

theorem round_exact {c : Cochain RoundThree G} (h : Closed c) : Exact c := by
  have : ConnectedSpace Boundary := projection.surjective.connectedSpace projection.continuous
  let f := Three.round ∘ toModel
  have q : IsOpenQuotientMap f := by
    have e := Three.round.isEmbedding.comp model_embedding
    have a : Function.Surjective f := Three.round.surjective.comp model_onto
    exact ⟨a,e.continuous,(show IsOpenEmbedding f from ⟨e,by
      rw [Set.range_eq_univ.mpr a];exact isOpen_univ⟩).isOpenMap⟩
  have t := h.pullback q.continuous
  have v := (exact_sewn hemispheres (c := pull c f)).mpr
    ⟨ball_exact (t.pullback hemispheres.left_continuous),
      ball_exact (t.pullback hemispheres.right_continuous)⟩
  obtain ⟨F,u⟩ := v
  exact exact_down q u (fun _ _ e => congrArg F
    (model_embedding.injective (Three.round.injective e)))

end Jones.Arborescent.Pillow.Geometry.Comparison
