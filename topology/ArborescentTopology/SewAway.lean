import ArborescentTopology.AffineSystem

/-!
# Local primitives on a closed union off a designated subset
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

def Away (A : Set X) (c : Cochain X G) : Prop :=
  ∀ x ∉ A, ∃ f, ∀ᶠ y in 𝓝 x, PrimitiveAt c f y

def Match (A : Set X) (c d : Cochain X G) : Prop :=
  ∀ x ∉ A, ∀ᶠ y in 𝓝 x, c x y = d x y

def Local (c : Cochain X G) (f : X → G) (i : X → W) (p : W) :=
  ∀ x, i x = p → ∀ᶠ y in 𝓝 x, PrimitiveAt c f y

omit [TopologicalSpace W] in
theorem Away.localize {c : Cochain X G} {i : X → W} {K : Set W} {p : W}
    (h : Away (i ⁻¹' K) c) (u : Function.Injective i) (k : p ∉ K) :
    ∃ f, Local c f i p := by
  by_cases e : ∃ x, i x = p
  · obtain ⟨x,rfl⟩ := e
    obtain ⟨f,t⟩ := h x k
    exact ⟨f,fun y j => by rw [u j];exact t⟩
  exact ⟨fun _ => 1,fun x j => (e ⟨x,j⟩).elim⟩

variable {l : Z → X} {r : Z → Y} {i : X → W} {j : Y → W} {K : Set W}
    {a : Cochain X G} {b : Cochain Y G} {p : W}

theorem match_seam (h : Joint l r i j) (d : Continuous l) (e : Continuous r)
    (u : Function.Injective r) (k : p ∉ K) (m : Match ((j ∘ r) ⁻¹' K) (pull a l) (pull b r))
    {f : X → G} {g : Y → G} (v : Local a f i p) (w : Local b g j p) :
    ∃ t : G, ∀ z, j (r z) = p → ∀ᶠ y in 𝓝 z, f (l y) = g (r y) * t := by
  by_cases s : ∃ z, j (r z) = p
  · obtain ⟨z,rfl⟩ := s
    refine ⟨(g (r z))⁻¹ * f (l z),fun y q => ?_⟩
    rw [u (h.right.injective q)]
    have n := (v _ ((h.meet _ _).mpr ⟨z,rfl,rfl⟩)).self_of_nhds
    filter_upwards [d.continuousAt.eventually n,
      e.continuousAt.eventually (w _ rfl).self_of_nhds,m z k] with x p₁ p₂ o
    change a (l z) (l x) * f (l z) = f (l x) at p₁
    change b (r z) (r x) * g (r z) = g (r x) at p₂
    change a (l z) (l x) = b (r z) (r x) at o
    rw [← p₁,← p₂,o,mul_assoc,mul_inv_cancel_left]
  exact ⟨1,fun z t => (s ⟨z,t⟩).elim⟩

theorem sew_local [CompactSpace Z] [T2Space Y] (h : Joint l r i j)
    (d : Continuous l) (e : Continuous r) (u : Function.Injective r)
    (v : Away (i ⁻¹' K) a) (w : Away (j ⁻¹' K) b)
    (m : Match ((j ∘ r) ⁻¹' K) (pull a l) (pull b r)) (p : W) :
    ∃ F : W → G, p ∉ K → Local a (F ∘ i) i p ∧ Local b (F ∘ j) j p := by
  by_cases k : p ∈ K
  · exact ⟨fun _ => 1,fun t => (t k).elim⟩
  obtain ⟨f,q⟩ := v.localize h.left.injective k
  obtain ⟨g,n⟩ := w.localize h.right.injective k
  obtain ⟨t,z⟩ := match_seam h d e u k m q n
  let G' y := g y * t
  let F := Function.extend i f (Function.extend j G' (fun _ => 1))
  have b₁ (x) : F (i x) = f x := h.left.injective.extend_apply _ _ _
  refine ⟨F,fun _ => ⟨by rw [show F ∘ i = f from funext b₁];exact q,?_⟩⟩
  rintro y rfl
  have b₂ : ∀ᶠ x in 𝓝 y, G' x = F (j x) := by
    have o : ∀ a, r a = y → ∀ᶠ x in 𝓝 a, f (l x) = G' (r x) :=
      fun x t => z x (congrArg _ t)
    filter_upwards [nearby e.isClosedMap o] with x l₁
    by_cases c : ∃ t, i t = j x
    · obtain ⟨y',s⟩ := c
      obtain ⟨a,rfl,rfl⟩ := (h.meet _ _).mp s
      rw [← s,b₁,l₁ a rfl]
    rw [show F (j x) = _ from Function.extend_apply' f
      (Function.extend j G' (fun _ => 1)) (j x) c,h.right.injective.extend_apply]
  filter_upwards [n _ rfl,b₂.eventually_nhds] with x a₁ a₂
  exact (a₁.right t).congr a₂

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
