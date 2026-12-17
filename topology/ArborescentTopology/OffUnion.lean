import ArborescentTopology.SewAway

/-!
# Gluing flat transport across a seam with punctures
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

variable {l : Z → X} {r : Z → Y} {i : X → W} {j : Y → W} {K : Set W}
    {a : Cochain X G} {b : Cochain Y G} {p : W}

variable [CompactSpace X] [CompactSpace Y] [T2Space W]

omit [TopologicalSpace Z] in
theorem across (h : Joint l r i j) (s : Spans i j) {P : W → Prop}
    (a : ∀ x, i x = p → ∀ᶠ u in 𝓝 x, P (i u))
    (b : ∀ y, j y = p → ∀ᶠ v in 𝓝 y, P (j v)) : ∀ᶠ z in 𝓝 p, P z := by
  filter_upwards [nearby h.left.continuous.isClosedMap a,
    nearby h.right.continuous.isClosedMap b] with w t u
  rcases s w with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact t x rfl
  exact u y rfl

theorem sew [CompactSpace Z] [T2Space Y] (h : Joint l r i j) (s : Spans i j)
    (d : Continuous l) (e : Continuous r) (u : Function.Injective r) (k : IsClosed K)
    (v : Away (i ⁻¹' K) a) (w : Away (j ⁻¹' K) b)
    (m : Match ((j ∘ r) ⁻¹' K) (pull a l) (pull b r)) :
    ∃ c : Cochain W G, Away K c ∧ Match (i ⁻¹' K) a (pull c i) ∧ Match (j ⁻¹' K) b (pull c j) := by
  choose F t using sew_local h d e u v w m
  let c : Cochain W G := fun p q => F p q * (F p p)⁻¹
  have P : Match (i ⁻¹' K) a (pull c i) := by
    intro x g
    filter_upwards [((t (i x) g).1 x rfl).self_of_nhds] with y q
    change a x y = F _ _ * (F _ _)⁻¹
    change a x y * F (i x) (i x) = F (i x) (i y) at q
    rw [← q,mul_inv_cancel_right]
  have Q : Match (j ⁻¹' K) b (pull c j) := by
    intro x g
    filter_upwards [((t (j x) g).2 x rfl).self_of_nhds] with y q
    change b x y = F _ _ * (F _ _)⁻¹
    change b x y * F (j x) (j x) = F (j x) (j y) at q
    rw [← q,mul_inv_cancel_right]
  refine ⟨c,?_,P,Q⟩
  intro p l₀
  refine ⟨F p,?_⟩
  filter_upwards [nearby h.left.continuous.isClosedMap (t p l₀).1,
    nearby h.right.continuous.isClosedMap (t p l₀).2,k.isOpen_compl.mem_nhds l₀] with q d₁ d₂ o
  apply across h s
  · rintro x rfl
    filter_upwards [d₁ x rfl,P x o] with y r₁ r₂
    exact (congrArg (fun z => z * F p (i x)) r₂.symm).trans r₁
  rintro x rfl
  filter_upwards [d₂ x rfl,Q x o] with y r₁ r₂
  exact (congrArg (fun z => z * F p (j x)) r₂.symm).trans r₁

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
