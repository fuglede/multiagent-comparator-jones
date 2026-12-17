import ArborescentTopology.LevelEdge

/-!
# Removing a residual translation from the gluing torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples Graph

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]

theorem filling_change {A B D : Set Ball} (C : TangleCover X A) (F : TangleCover Y B)
    (G : TangleCover Z D) (u : Y ≃ₜ Z) (h : ∀ t, u (F.port t) = G.port t) :
    Nonempty ((filling C F).Space ≃ₜ (filling C G).Space) := by
  let P := filling C F
  let Q := filling C G
  have a : Joint P.l P.r Q.left (Q.right ∘ u) := by
    refine ⟨Q.left_embedding,Q.right_embedding.comp u.isEmbedding,?_⟩
    intro x y
    rw [Function.comp_apply,Q.meet]
    exact exists_congr fun t => and_congr_right fun _ => by
      change u y = G.port (seam t) ↔ y = F.port (seam t)
      rw [← h,u.injective.eq_iff]
  have s : Spans Q.left (Q.right ∘ u) := by
    intro z
    rcases Q.sides z with d|⟨y,rfl⟩
    · exact .inl d
    obtain ⟨w,rfl⟩ := u.surjective y
    exact .inr ⟨w,rfl⟩
  obtain ⟨e,_⟩ := (ports P).equivalence a P.sides s
  exact ⟨e⟩

def turnDisplacement (k : V) : Torus := wrap (-k.p,k.q-1)

theorem displaced (k : V) (t : Torus) :
    (rechart ⟨returnTurn,k⟩ (by rfl)).symm (rotateThree t) = t + turnDisplacement k := by
  obtain ⟨⟨u,v⟩,rfl⟩ := wrap_quotient.surjective t
  change lift _ (rotateThree (phase u,phase v)) = wrap (u-k.p,v+(k.q-1))
  rw [turn_three]
  change lift _ (wrap (1-v,u)) = _
  rw [lift_wrap]
  apply congrArg wrap
  simp only [undoMark,returnTurn,M.inv,M.act,V.sign,affine,shift,linear,Prod.mk.injEq]
  push_cast
  constructor <;> ring

def displacedPiece (x : Expr) (k : V) :=
  (piece x).mark returnTurn k (by decide)

theorem change_turn (x : Expr) (k : V) :
    ∃ e : (piece (turn3 x)).X ≃ₜ (displacedPiece x k).X,
      ∀ t, e ((piece (turn3 x)).cover.port t) = (displacedPiece x k).cover.port t := by
  obtain ⟨C⟩ := (bordered x).collar
  obtain ⟨e,h⟩ := extend_boundary C (translation (turnDisplacement k))
  refine ⟨e,?_⟩
  intro t
  obtain ⟨t,rfl⟩ := rotateThree.surjective t
  rw [turn_chart]
  have j := h t
  rw [translation_start,translation_end,← displaced] at j
  exact j

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}

theorem displaced_splice (x y : Expr) (k : V) (h : BranchMap r τ K) (j : Standard τ)
    (m : Ambient K (Three.round '' numerator (place x)
      (Geometry.action returnTurn k (place y)))) :
    Nonempty ((splice x (turn3 y)).Space ≃ₜ W) := by
  have b := (axial y).mark ⟨returnTurn,k⟩ (by rfl)
  obtain ⟨_,v,_⟩ := presented_cover (piece x).cover (displacedPiece y k).cover m
  obtain ⟨e,_⟩ := Comparison.unique v h ((axial x).close b) j
  obtain ⟨f,t⟩ := change_turn y k
  obtain ⟨g⟩ := filling_change (piece x).cover (piece (turn3 y)).cover
    (displacedPiece y k).cover f t
  exact ⟨g.trans e⟩

end Jones.Arborescent.Pillow.Geometry.Direct
