import ArborescentTopology.PortStrip

/-!
# Transporting a gluing determined by two embedded compact pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y Z W U : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace U]

structure Joint (l : Z → X) (r : Z → Y) (f : X → W) (g : Y → W) : Prop where
  left : IsEmbedding f
  right : IsEmbedding g
  meet : ∀ x y, f x = g y ↔ ∃ z, x = l z ∧ y = r z

def Spans (f : X → W) (g : Y → W) := ∀ w, (∃ x, f x = w) ∨ ∃ y, g y = w

variable {l : Z → X} {r : Z → Y} {f : X → W} {g : Y → W} {p : X → U} {q : Y → U}

theorem Joint.touch (a : Joint l r f g) (z : Z) : f (l z) = g (r z) :=
  (a.meet _ _).mpr ⟨z,rfl,rfl⟩

theorem Joint.identical (a : Joint l r f g) (b : Joint l r p q) (x y : X ⊕ Y) :
    Sum.elim f g x = Sum.elim f g y ↔ Sum.elim p q x = Sum.elim p q y := by
  cases x <;> cases y
  · exact a.left.injective.eq_iff.trans b.left.injective.eq_iff.symm
  · exact (a.meet _ _).trans (b.meet _ _).symm
  · exact eq_comm.trans (((a.meet _ _).trans (b.meet _ _).symm).trans eq_comm)
  exact a.right.injective.eq_iff.trans b.right.injective.eq_iff.symm

variable [CompactSpace X] [CompactSpace Y] [T2Space W] [T2Space U]

theorem Joint.map (a : Joint l r f g) (b : Joint l r p q) (s : Spans f g) :
    ∃ h : W → U, IsEmbedding h ∧ (∀ x, h (f x) = p x) ∧ (∀ y, h (g y) = q y) := by
  let F := Sum.elim f g
  let G := Sum.elim p q
  have t : IsQuotientMap F := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (a.left.continuous.sumElim a.right.continuous)
    intro w
    rcases s w with ⟨x,e⟩|⟨y,e⟩
    · exact ⟨.inl x,e⟩
    exact ⟨.inr y,e⟩
  let h := G ∘ Function.surjInv t.surjective
  have k (x) : h (F x) = G x :=
    (a.identical b _ _).mp (Function.rightInverse_surjInv t.surjective _)
  have c : Continuous h := by
    apply t.continuous_iff.mpr
    rw [show h ∘ F = G from funext k]
    exact b.left.continuous.sumElim b.right.continuous
  have m : CompactSpace W := t.surjective.compactSpace t.continuous
  refine ⟨h,?_,fun x => k (.inl x),fun y => k (.inr y)⟩
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro u v e
  obtain ⟨x,rfl⟩ := t.surjective u
  obtain ⟨y,rfl⟩ := t.surjective v
  rw [k,k] at e
  exact (a.identical b x y).mpr e

theorem Joint.equivalence (a : Joint l r f g) (b : Joint l r p q) (s : Spans f g)
    (t : Spans p q) :
    ∃ h : W ≃ₜ U, (∀ x, h (f x) = p x) ∧ (∀ y, h (g y) = q y) := by
  obtain ⟨h,c,d,e⟩ := a.map b s
  have o : Function.Surjective h := by
    intro w
    rcases t w with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,d x⟩
    exact ⟨_,e y⟩
  have m : CompactSpace W := by
    have u : Function.Surjective (Sum.elim f g) := by
      intro w
      rcases s w with ⟨x,w⟩|⟨y,w⟩
      · exact ⟨.inl x,w⟩
      exact ⟨.inr y,w⟩
    exact u.compactSpace (a.left.continuous.sumElim a.right.continuous)
  exact ⟨(Equiv.ofBijective _ ⟨c.injective,o⟩).toHomeomorphOfContinuousClosed
    c.continuous c.continuous.isClosedMap,d,e⟩

theorem ports [TopologicalSpace Z] [CompactSpace Z] [T2Space X] [T2Space Y]
    (P : Ports Z X Y) : Joint P.l P.r P.left P.right :=
  ⟨P.left_embedding,P.right_embedding,fun _ _ => P.meet⟩

end Jones.Arborescent.Pillow.Geometry.Graph
