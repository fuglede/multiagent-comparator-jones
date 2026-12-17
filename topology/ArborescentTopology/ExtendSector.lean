import ArborescentTopology.TaperPort

/-!
# Adding a full family of half-disks preserves the homeomorphism type
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {b : Bool}
    {f : X → RoundThree} {g : Solid → RoundThree}

theorem extend_sector [CompactSpace X] [T2Space X] (T : Taper i b)
    (k : IsEmbedding f) (j : IsEmbedding g)
    (m : ∀ x z, f x = g (sector b z) ↔ x = i (belt b z.2) ∧ depth z = 0) :
    ∃ F : X → RoundThree, IsEmbedding F ∧ (∀ x, F (T.inside x) = f x) ∧
      ∀ z, F (T.add z) = g (sector b z) := by
  let U := Sum.elim T.inside T.add
  let V := Sum.elim f (g ∘ sector b)
  have q : IsQuotientMap U := by
    refine IsQuotientMap.of_surjective_continuous ?_ (T.embed.continuous.sumElim T.cont)
    intro x
    rcases T.span x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl y,rfl⟩
    exact ⟨.inr z,rfl⟩
  have e (x y) : U x = U y ↔ V x = V y := by
    cases x <;> cases y
    · exact T.embed.injective.eq_iff.trans k.injective.eq_iff.symm
    · exact (T.joint _ _).trans (m _ _).symm
    · exact eq_comm.trans (((T.joint _ _).trans (m _ _).symm).trans eq_comm)
    rw [show ∀ z w, V (.inr z) = V (.inr w) ↔ sector b z = sector b w from
      fun _ _ => j.injective.eq_iff,sector_eq]
    simpa only [U,Sum.elim_inr,true_or,and_true] using T.equal _ _
  let F := V ∘ Function.surjInv q.surjective
  have r (x) : F (U x) = V x := (e _ _).mp (Function.rightInverse_surjInv q.surjective (U x))
  have c : Continuous F := by
    apply q.continuous_iff.mpr
    rw [show F ∘ U = V from funext r]
    exact k.continuous.sumElim (j.continuous.comp (sector_continuous _))
  refine ⟨F,?_,fun x => r (.inl x),fun z => r (.inr z)⟩
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y
  obtain ⟨z,rfl⟩ := q.surjective x
  obtain ⟨w,rfl⟩ := q.surjective y
  rw [r,r]
  exact (e _ _).mpr

structure Enlarged (i : Torus → X) (b : Bool) (f : X → RoundThree)
    (g : Solid → RoundThree) (F : X → RoundThree) : Prop where
  embedding : IsEmbedding F
  range : ∀ p, p ∈ Set.range F ↔ p ∈ Set.range f ∨ p ∈ Set.range (g ∘ sector b)
  attached : ∀ v, F (i (belt b v)) = g (middle v)
  fixed : ∀ v, F (i (belt (!b) v)) = f (i (belt (!b) v))

theorem enlarge [CompactSpace X] [T2Space X] (c : Bordered i) (k : IsEmbedding f)
    (j : IsEmbedding g)
    (m : ∀ x z, f x = g (sector b z) ↔ x = i (belt b z.2) ∧ depth z = 0) :
    ∃ F, Enlarged i b f g F := by
  obtain ⟨H⟩ := c.collar
  obtain ⟨T⟩ := taper H b
  obtain ⟨F,d,r,s⟩ := extend_sector T k j m
  refine ⟨F,d,?_,?_,?_⟩
  · intro p
    constructor
    · rintro ⟨x,rfl⟩
      rcases T.span x with ⟨x,rfl⟩|⟨z,rfl⟩
      · exact .inl ⟨_,(r _).symm⟩
      exact .inr ⟨_,(s _).symm⟩
    rintro (⟨x,rfl⟩|⟨z,rfl⟩)
    · exact ⟨_,r x⟩
    exact ⟨_,s z⟩
  · intro v
    rw [← T.top,s,sector_middle]
  intro v
  exact (congrArg F (T.other _).symm).trans (r _)

end Jones.Arborescent.Pillow.Geometry.Direct
