import ArborescentTopology.FibreHalves

/-!
# Torus knots on the boundary of the product of two disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Graph
open Comparison.ProductSphere (Surface first second on_edge pack equal tube tube_embedding)

def otherTube (z : Solid) : Surface :=
  pack z.1 (rim z.2) (by
    rw [(rim_boundary _).mpr ⟨z.2,rfl⟩,max_eq_right (norm_bounds _).2])

theorem other_embedding : IsEmbedding otherTube := by
  have t : Continuous otherTube := by
    unfold otherTube pack
    apply Continuous.subtype_mk
    have e := (rim_continuous.comp (continuous_snd : Continuous (Prod.snd : Solid → Angle))).subtype_val
    exact (continuous_fst.subtype_val.prodMk e.fst).prodMk e.snd
  exact (t.isClosedEmbedding fun _ _ h => Prod.ext (equal.mp h).1
    (rim_injective (equal.mp h).2)).isEmbedding

def exchange := Homeomorph.prodComm Angle Angle

theorem product_joint : Joint (wall ∘ exchange) wall tube otherTube := by
  refine ⟨tube_embedding,other_embedding,?_⟩
  rintro ⟨d,a⟩ ⟨e,b⟩
  constructor
  · intro j
    obtain ⟨x,y⟩ := equal.mp j
    exact ⟨(a,b),Prod.ext y rfl,Prod.ext x.symm rfl⟩
  rintro ⟨t,h,k⟩
  rw [h,k]
  exact equal.mpr ⟨rfl,rfl⟩

theorem product_span : Spans tube otherTube := by
  intro p
  rcases max_eq_iff.mp (on_edge p) with ⟨h,_⟩|⟨h,_⟩
  · obtain ⟨a,r⟩ := (rim_boundary _).mp h
    exact .inl ⟨(second p,a),equal.mpr ⟨r,rfl⟩⟩
  obtain ⟨a,r⟩ := (rim_boundary _).mp h
  exact .inr ⟨(first p,a),equal.mpr ⟨rfl,r⟩⟩

def torus (z : Torus) := Comparison.ProductSphere.toRound (tube (wall (exchange z)))

theorem torus_embedding : IsEmbedding torus :=
  Comparison.ProductSphere.toRound.isEmbedding.comp
    (tube_embedding.comp (wall_embedding.comp exchange.isEmbedding))

/-- The two angular coordinates on the product torus have period two. -/
def torusCurve (p q : ℤ) := Set.range (torus ∘ line ⟨p,q⟩ ⟨0,0⟩)

/-- Equivalence of pairs. No choice of orientation of the ambient three-sphere. -/
def TorusKnot (K : Set RoundThree) (p q : ℤ) :=
  ∃ e : RoundThree ≃ₜ RoundThree, e '' K = torusCurve p q

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] {i : Torus → X} {j : Torus → Y}
    {f : X → RoundThree} {g : Y → RoundThree}

theorem product_comparison (a : Joint i j f g) (b : Spans f g)
    (u : X ≃ₜ Solid) (v : Y ≃ₜ Solid) (h : Torus ≃ₜ Torus)
    (l : ∀ t, u (i t) = wall (exchange (h t))) (r : ∀ t, v (j t) = wall (h t)) :
    ∃ e : RoundThree ≃ₜ RoundThree, ∀ t, e (f (i t)) = torus (h t) := by
  have p : Joint i j (tube ∘ u) (otherTube ∘ v) := by
    refine ⟨tube_embedding.comp u.isEmbedding,other_embedding.comp v.isEmbedding,?_⟩
    intro x y
    rw [Function.comp_apply,Function.comp_apply,product_joint.meet]
    constructor
    · rintro ⟨t,k,m⟩
      obtain ⟨z,rfl⟩ := h.surjective t
      exact ⟨z,u.injective (k.trans (l _).symm),v.injective (m.trans (r _).symm)⟩
    rintro ⟨z,rfl,rfl⟩
    exact ⟨_,l z,r z⟩
  have q : Spans (tube ∘ u) (otherTube ∘ v) := by
    intro z
    rcases product_span z with ⟨x,rfl⟩|⟨y,rfl⟩
    · obtain ⟨w,rfl⟩ := u.surjective x
      exact .inl ⟨w,rfl⟩
    obtain ⟨w,rfl⟩ := v.surjective y
    exact .inr ⟨w,rfl⟩
  obtain ⟨e,t,_⟩ := a.equivalence p b q
  refine ⟨e.trans Comparison.ProductSphere.toRound,fun z => ?_⟩
  exact congrArg Comparison.ProductSphere.toRound
    ((t _).trans (congrArg tube (l z)))

end Jones.Arborescent.Pillow.Geometry.Direct
