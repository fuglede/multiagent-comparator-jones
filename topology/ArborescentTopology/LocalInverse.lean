import ArborescentTopology.ProjectionSides

/-!
# Local inverses on compact sheets
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem invert [T2Space Y] {A : Set X} {x : X} {f : X → Y}
    (c : Continuous f) (a : IsCompact A) (i : Set.InjOn f A) (b : A ∈ 𝓝 x)
    (d : f '' A ∈ 𝓝 (f x)) :
    ∃ g : Y → X, (∀ z ∈ A, g (f z) = z) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y ∧ map g (𝓝 y) = 𝓝 (g y) := by
  let z : A := ⟨x,mem_of_mem_nhds b⟩
  have : Nonempty A := ⟨z⟩
  have := isCompact_iff_compactSpace.mp a
  let F := A.domRestrict f
  have h : IsEmbedding F := (c.continuousOn.domRestrict.isClosedEmbedding
    (Set.injOn_iff_injective.mp i)).isEmbedding
  let G := Function.invFun F
  have j : G ∘ F = id := funext (Function.leftInverse_invFun h.injective)
  let g := Subtype.val ∘ G
  have l (y) (k : y ∈ A) : g (f y) = y := congrArg Subtype.val (congrFun j ⟨y,k⟩)
  have w : f '' A = Set.range F := by
    ext y
    exact ⟨fun ⟨u,m,e⟩ => ⟨⟨u,m⟩,e⟩,fun ⟨u,e⟩ => ⟨_,u.prop,e⟩⟩
  rw [w] at d
  have r : ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    filter_upwards [d] with _ v
    obtain ⟨u,rfl⟩ := v
    exact congrArg f (l _ u.prop)
  have v : ContinuousAt g (f x) := by
    apply (h.isInducing.continuousAt_iff' (x := z) d).mp
    show ContinuousAt (Subtype.val ∘ (G ∘ F)) z
    rw [j,Function.comp_id]
    exact continuousAt_subtype_val
  refine ⟨g,l,?_⟩
  have u : A ∈ 𝓝 (g (f x)) := by rwa [l _ z.prop]
  filter_upwards [eventually_eventually_nhds.mpr r,v (interior_mem_nhds.mpr u)] with y s t
  have e : f (g y) = y := s.self_of_nhds
  refine ⟨e,?_⟩
  have p := mem_interior_iff_mem_nhds.mp t
  have k : Set.range F ∈ 𝓝 (f (g y)) := by
    rw [e,← w]
    exact s.mono (fun w h => ⟨_,(G w).prop,h⟩)
  have a : ContinuousAt g y := by
    rw [← e]
    apply (h.isInducing.continuousAt_iff' (x := G y) k).mp
    show ContinuousAt (Subtype.val ∘ (G ∘ F)) (G y)
    rw [j,Function.comp_id]
    exact continuousAt_subtype_val
  refine le_antisymm a ?_
  have h : map f (𝓝 (g y)) ≤ 𝓝 y := by
    calc
      _ ≤ 𝓝 (f (g y)) := c.continuousAt
      _ = _ := congrArg nhds e
  have m : (g ∘ f) =ᶠ[𝓝 (g y)] id := by filter_upwards [p] with z d;exact l _ d
  simpa only [map_map,map_congr m,map_id] using map_mono (m := g) h

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
