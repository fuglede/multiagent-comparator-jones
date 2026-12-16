import ArborescentTopology.ArcSum
import ArborescentTopology.Normalized

/-!
# A single cycle gives an embedded circle in the round three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

open Three

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem IsCircle.image {A : Set X} (h : IsCircle A) (f : X ≃ₜ Y) : IsCircle (f '' A) :=
  ⟨h.some.trans (f.image A)⟩

theorem IsCircle.embedding {A : Set X} (h : IsCircle A) :
    ∃ f : AddCircle (2:ℝ) → X, IsEmbedding f ∧ Set.range f = A := by
  obtain ⟨e⟩ := h
  refine ⟨Subtype.val ∘ e, IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact (e t).property
  · intro a
    obtain ⟨t,h⟩ := e.surjective ⟨x,a⟩
    exact ⟨t, congrArg Subtype.val h⟩

theorem WiredAt.circuit [T2Space X] {S T : Set X} {p q : Wiring} {f : Port → X}
    (l : WiredAt S p f) (r : WiredAt T q f) (h : p.single q)
    (j : ∀ x ∈ S, x ∈ T → x ∈ Set.range f) : IsCircle (S ∪ T) := by
  unfold Wiring.single at h
  cases p <;> cases q <;> simp at h
  all_goals unfold WiredAt at l r
  all_goals
    first
    | apply l.last.circle r.swap.last
    | apply l.circle r.swap.reverse
    | apply l.circle r.swap.last
    | apply l.last.circle r.swap.reverse
  all_goals
    intro x a b
    obtain ⟨⟨(_|_),(_|_)⟩,rfl⟩ := j x a b <;> simp

attribute [local irreducible] Ball.pt hem

theorem single_circle (d e : Diagram) (h : SingleCycle d e) : IsCircle (d.close e) := by
  have l := WiredAt.image (d.wired h.1) (hem_continuous false) (hem_embedding false).injective
  have r := WiredAt.image (e.wired h.2.1).mirror (hem_continuous true) (hem_embedding true).injective
  have u : hem true ∘ corner = hem false ∘ corner :=
    funext fun _ => hem_eq.mpr ⟨rfl, Or.inr ⟨_,rfl⟩⟩
  rw [u] at r
  apply IsCircle.image _ Three.round
  apply l.circuit r h
  rintro _ ⟨x,a,rfl⟩ ⟨y,_,m⟩
  obtain ⟨_, c | ⟨p,rfl⟩⟩ := hem_eq.mp m.symm
  · cases c
  obtain ⟨z,rfl⟩ := (d.boundary_endpoints p).mp a
  exact ⟨z,rfl⟩

theorem knot_embedding (d e : Diagram) (h : SingleCycle d e) :
    ∃ f : AddCircle (2:ℝ) → RoundThree, IsEmbedding f ∧ Set.range f = d.close e :=
  (single_circle d e h).embedding

theorem unit_circle (d e : Diagram) (w : ℤ) (v : Raw.Laurent.Poly)
    (h : ∀ n, normalized d e w n = Raw.Laurent.coeff (Raw.Laurent.substitute v) n)
    (u : V.UnitVal (Raw.Laurent.value v)) : IsCircle (d.close e) :=
  single_circle _ _ (single_of_represents (represents h) u)

end Jones.Arborescent.Pillow.Geometry.Diagram
