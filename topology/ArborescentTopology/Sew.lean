import ArborescentTopology.HausdorffQuotient

/-!
# Gluing compact Hausdorff pieces by a pair of boundary embeddings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

structure Ports (Z X Y : Type) [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y] where
  l : Z → X
  r : Z → Y
  a : IsEmbedding l
  b : IsEmbedding r

namespace Ports

variable {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
variable (P : Ports Z X Y)

def Same (a b : X ⊕ Y) :=
  a = b ∨ (∃ z, a = .inl (P.l z) ∧ b = .inr (P.r z)) ∨
    (∃ z, a = .inr (P.r z) ∧ b = .inl (P.l z))

theorem equivalence : Equivalence P.Same := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · rintro a b (rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨z,rfl,rfl⟩)
    · exact .inr (.inl ⟨z,rfl,rfl⟩)
  rintro a b c (rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩) v
  · exact v
  · rcases v with rfl|⟨_,h,_⟩|⟨t,h,rfl⟩
    · exact .inr (.inl ⟨z,rfl,rfl⟩)
    · cases h
    · exact .inl (congrArg (Sum.inl ∘ P.l) (P.b.injective (Sum.inr.inj h)))
  rcases v with rfl|⟨t,h,rfl⟩|⟨_,h,_⟩
  · exact .inr (.inr ⟨z,rfl,rfl⟩)
  · exact .inl (congrArg (Sum.inr ∘ P.r) (P.a.injective (Sum.inl.inj h)))
  · cases h

abbrev Space := Quot P.Same
def left (x : X) : P.Space := Quot.mk _ (.inl x)
def right (y : Y) : P.Space := Quot.mk _ (.inr y)

theorem exact_iff {a b} : Quot.mk P.Same a = Quot.mk P.Same b ↔ P.Same a b :=
  ⟨Quotient.exact (s := ⟨P.Same,P.equivalence⟩),Quot.sound⟩

theorem left_inj : Function.Injective P.left := by
  intro x y h
  rcases P.exact_iff.mp h with e|⟨_,_,e⟩|⟨_,e,_⟩
  · exact Sum.inl.inj e
  · cases e
  · cases e

theorem right_inj : Function.Injective P.right := by
  intro x y h
  rcases P.exact_iff.mp h with e|⟨_,e,_⟩|⟨_,_,e⟩
  · exact Sum.inr.inj e
  · cases e
  · cases e

theorem meet {x y} : P.left x = P.right y ↔ ∃ z, x = P.l z ∧ y = P.r z := by
  rw [left,right,P.exact_iff,Same]
  simp

theorem seam (z : Z) : P.left (P.l z) = P.right (P.r z) := P.meet.mpr ⟨z,rfl,rfl⟩

theorem sides (z : P.Space) : (∃ x, P.left x = z) ∨ ∃ y, P.right y = z := by
  induction z using Quot.inductionOn with
  | _ s => cases s with
    | inl x => exact .inl ⟨x,rfl⟩
    | inr y => exact .inr ⟨y,rfl⟩

theorem left_continuous : Continuous P.left :=
  (continuous_quot_mk (r := P.Same)).comp continuous_inl

theorem right_continuous : Continuous P.right :=
  (continuous_quot_mk (r := P.Same)).comp continuous_inr

variable {W : Type} {f : X → W} {g : Y → W}

def combine (e : ∀ z, f (P.l z) = g (P.r z)) : P.Space → W :=
  Quot.lift (Sum.elim f g) (by
    rintro a b (rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩)
    · rfl
    · exact e z
    · exact (e z).symm)

theorem combine_left (e : ∀ z, f (P.l z) = g (P.r z)) (x) :
    P.combine e (P.left x) = f x := rfl

theorem combine_right (e : ∀ z, f (P.l z) = g (P.r z)) (y) :
    P.combine e (P.right y) = g y := rfl

theorem continuous_combine [TopologicalSpace W] (e : ∀ z, f (P.l z) = g (P.r z))
    (a : Continuous f) (b : Continuous g) : Continuous (P.combine e) :=
  continuous_quot_lift _ (a.sumElim b)

variable [CompactSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

instance spaceT2 : T2Space P.Space := by
  apply hausdorff (isQuotientMap_quot_mk (r := P.Same))
  let l := (Sum.inl : X → X ⊕ Y) ∘ P.l
  let r := (Sum.inr : Y → X ⊕ Y) ∘ P.r
  have a : Continuous l := continuous_inl.comp P.a.continuous
  have b : Continuous r := continuous_inr.comp P.b.continuous
  have e : {z : (X ⊕ Y) × (X ⊕ Y) | Quot.mk P.Same z.1 = Quot.mk P.Same z.2} =
      Set.diagonal _ ∪ (Set.range (fun t => (l t,r t)) ∪ Set.range (fun t => (r t,l t))) := by
    ext z
    simp only [Set.mem_ofPred_eq,exact_iff,Same,Set.mem_union,Set.mem_range,
      Set.mem_diagonal_iff,l,r,Function.comp_apply,Prod.ext_iff]
    grind
  rw [e]
  exact isClosed_diagonal.union
    ((isCompact_range (a.prodMk b)).isClosed.union (isCompact_range (b.prodMk a)).isClosed)

theorem left_embedding : IsEmbedding P.left :=
  (P.left_continuous.isClosedEmbedding P.left_inj).isEmbedding

theorem right_embedding : IsEmbedding P.right :=
  (P.right_continuous.isClosedEmbedding P.right_inj).isEmbedding

end Ports

end Jones.Arborescent.Pillow.Geometry.Branched
