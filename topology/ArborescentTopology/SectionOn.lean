import ArborescentTopology.SectionDescent

/-!
# Sections on closed sets and descent along compact parametrizations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

structure SectionOn (p : E → W) (f : W → E) (A : Set W) : Prop where
  cont : ContinuousOn f A
  over : ∀ x ∈ A, p (f x) = x

theorem SectionOn.restrict (s : SectionOn p f A) (d : B ⊆ A) : SectionOn p f B :=
  ⟨s.cont.mono d,fun _ e => s.over _ (d e)⟩

theorem SectionOn.combine (s : SectionOn p f A) (t : SectionOn p g B)
    (a : IsClosed A) (b : IsClosed B) (e : Set.EqOn f g (A ∩ B)) :
    ∃ k, SectionOn p k (A ∪ B) ∧ Set.EqOn k f A ∧ Set.EqOn k g B := by
  classical
  let k := A.piecewise f g
  have l : Set.EqOn k f A := A.piecewise_eqOn f g
  have u : Set.EqOn k g B := by
    intro x h
    by_cases v : x ∈ A
    · exact (l v).trans (e ⟨v,h⟩)
    exact A.piecewise_eq_of_notMem _ _ v
  refine ⟨k,⟨(s.cont.congr l).union_of_isClosed (t.cont.congr u) a b,?_⟩,l,u⟩
  rintro x (h|h)
  · rw [l h,s.over x h]
  rw [u h,t.over x h]

theorem descend_section {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [T2Space W] {q : X → W} {b : X → E}
    (c : Continuous q) (d : Continuous b) (v : ∀ x, p (b x) = q x)
    (u : ∀ x y, q x = q y → b x = b y) :
    ∃ f, SectionOn p f (Set.range q) ∧ ∀ x, f (q x) = b x := by
  let f := b ∘ Function.invFun q
  have m (x) : f (q x) = b x := u _ _ (Function.invFun_eq ⟨x,rfl⟩)
  have a : IsQuotientMap (Set.rangeFactorization q) :=
    c.rangeFactorization.isClosedMap.isQuotientMap c.rangeFactorization Set.rangeFactorization_surjective
  refine ⟨f,⟨continuousOn_iff_continuous_domRestrict.mpr
    (a.continuous_iff.mpr (d.congr fun x => (m x).symm)),?_⟩,m⟩
  rintro _ ⟨x,rfl⟩
  rw [m,v]

end Jones.Arborescent.Pillow.Geometry.Comparison
