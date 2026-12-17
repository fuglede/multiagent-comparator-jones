import ArborescentTopology.FibreKnot

/-!
# Every standard cover in the family is a trefoil splice
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Examples Alexander

/-- Count summands by actual decompositions along twice-punctured spheres. -/
inductive Trefoils : ℕ → Set RoundThree → Prop
  | one {K} : TorusKnot K 2 3 → Trefoils 1 K
  | sum {n K L M} : TorusKnot L 2 3 → Trefoils n M → KnotSum K L M → Trefoils (n+1) K

theorem Chain.trefoils {b : Bool} {cs : List Bool} {K : Set RoundThree} (h : Chain b cs K) :
    Trefoils (cs.length+1) K := by
  induction cs generalizing K with
  | nil =>
    obtain ⟨E,rfl⟩ := h
    exact .one (trefoil _ E)
  | cons c cs ih =>
    obtain ⟨E,L,s,j⟩ := h
    exact .sum (trefoil _ E) (ih s) j

theorem left_trefoils {n p : ℕ} (a : 0 < n) (b : p ≤ n)
    (E : Realization (piece (FamilyPoly.input n p)).cover.port verticalChart) :
    Trefoils n E.knot := by
  have t := (series_sum (FamilyPoly.lastHand p) (FamilyPoly.hands n p) E).trefoils
  rw [FamilyPoly.count a b] at t
  exact t

/-- A gluing of two actual exteriors. The cap charts interchange
the meridians and longitudes across the seam. The longitude on
each side vanishes in the exterior's abelianized fundamental group. -/
def TrefoilSplice (W : Type) [TopologicalSpace W] (n : ℕ) :=
  ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
    (i : Torus → X) (j : Torus → Y)
    (E : Realization i verticalChart) (F : Realization j horizontalChart)
    (f : X → W) (g : Y → W),
    Trefoils n E.knot ∧ TorusKnot F.knot 2 3 ∧
    Profile i ⟨1,0⟩ ∧ Profile j ⟨0,1⟩ ∧
    HasCoefficient X n ∧ HasCoefficient Y 1 ∧
    Joint i (j ∘ seam) f g ∧ Spans f g

variable {W : Type} [TopologicalSpace W] {n p : ℕ}

theorem trefoil_splice (a : 0 < n) (b : p ≤ n)
    (e : (splice (FamilyPoly.input n p) partner).Space ≃ₜ W) :
    TrefoilSplice W n := by
  obtain ⟨_,u,c,⟨E⟩⟩ := left_data (inputs a b)
  obtain ⟨_,v,d,⟨F⟩⟩ := right_data
  rw [Int.cast_natCast] at c
  let P := splice (FamilyPoly.input n p) partner
  refine ⟨_,_,_,_,_,_,E,F,e ∘ P.left,e ∘ P.right,left_trefoils a b E,partner_trefoil F,
    u,v,c,d,⟨e.isEmbedding.comp P.left_embedding,e.isEmbedding.comp P.right_embedding,?_⟩,?_⟩
  · intro x y
    exact e.injective.eq_iff.trans P.meet
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rcases P.sides x with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

theorem family_manifold [CompactSpace W] [T2Space W] (a : 0 < n) (b : p ≤ n)
    {r : W → RoundThree} {τ : W → W} (h : BranchMap r τ (Series.knot n p)) (k : Standard τ) :
    ClosedThree W ∧ ClosedTree W ∧
    (∀ z, Subsingleton (Group.Abelianization (FundamentalGroup W z))) ∧ TrefoilSplice W n := by
  obtain ⟨_,d,_,_,t,j,_⟩ := standard_splice (FamilyPoly.input n p) partner
  obtain ⟨e,_⟩ := Comparison.unique t h j k
  let P : Presentation (Series.knot n p) :=
    ⟨Series.left n p,Series.right,Screen.ambient_refl _⟩
  have m := (Series.family n a).1 ⟨p,by omega⟩
  have u : V.UnitVal (Laurent.value P.coefficients) := .inl m.2.2.1
  exact ⟨(d.transport e).manifold,d.transport e,fun z =>
    (knot_iff P h k z).mpr ⟨m.1,u⟩,trefoil_splice a b e⟩

end Jones.Arborescent.Pillow.Geometry.Direct
