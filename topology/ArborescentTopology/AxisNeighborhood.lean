import ArborescentTopology.Spiral

/-!
# Approaches to a branch point in the base of a standard cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

attribute [local instance] radius_connected

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {τ : X → X} {r : X → Y} {K : Set Y} {y : Y}

structure Window (_h : BranchMap r τ K) (y : Y) where
  put : Block → X
  embed : IsEmbedding put
  center : r (put pivot) = y
  near : Set.range put ∈ 𝓝 (put pivot)
  turn : ∀ z, put (Charts.flip z) = τ (put z)

theorem window (h : BranchMap r τ K) (a : Standard τ) (k : y ∈ K) {U : Set Y}
    (j : U ∈ 𝓝 y) : ∃ w : Window h y, ∀ z, r (w.put z) ∈ U := by
  obtain ⟨x,rfl⟩ := h.quotient.surjective y
  obtain ⟨f,t,e,m,v,b⟩ := a x ((h.fixed x).mp k) (r ⁻¹' U)
    (h.quotient.continuous.continuousAt j)
  exact ⟨⟨f,t,congrArg r e,by rwa [e],b⟩,v⟩

namespace Window
variable {h : BranchMap r τ K} (w : Window h y)

def path := w.put ∘ spiral

def base := r ∘ w.path

theorem path_continuous : Continuous w.path := w.embed.continuous.comp spiral_continuous

theorem continuous : Continuous w.base := h.quotient.continuous.comp w.path_continuous

theorem path_turn (z : Domain) : w.path (z.1,z.2+1) = τ (w.path z) := by
  simp only [path,Function.comp_apply,spiral_turn,w.turn]

theorem same (z : Domain) : w.base (z.1,z.2+1) = w.base z := by
  simp only [base,Function.comp_apply,w.path_turn,h.over]

theorem unbranched (z : Domain) : w.base z ∉ K := by
  intro t
  apply spiral_free z
  exact w.embed.injective ((w.turn _).trans ((h.fixed _).mp t))

theorem reach {z : Block} (k : r (w.put z) ∉ K) : z ∈ Set.range spiral := by
  rw [spiral_range]
  exact fun e => k ((h.fixed _).mpr ((w.turn _).symm.trans (congrArg _ e)))

theorem image : Set.range w.base = r '' (Set.range w.put) ∩ Kᶜ := by
  ext u
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_,⟨spiral z,rfl⟩,rfl⟩,w.unbranched _⟩
  rintro ⟨⟨_,⟨z,rfl⟩,rfl⟩,k⟩
  obtain ⟨v,rfl⟩ := w.reach k
  exact ⟨v,rfl⟩

theorem local_surjection :
    ∀ᶠ u in 𝓝 y, u ∈ Kᶜ → ∃ z, w.base z = u ∧ map w.base (𝓝 z) = 𝓝 u := by
  have t : r '' interior (Set.range w.put) ∈ 𝓝 y := by
    rw [← congrArg nhds w.center]
    exact h.openMap.image_mem_nhds (interior_mem_nhds.mpr w.near)
  filter_upwards [t] with u e k
  obtain ⟨x,m,rfl⟩ := e
  obtain ⟨z,rfl⟩ := interior_subset m
  obtain ⟨v,rfl⟩ := w.reach k
  have a := w.embed.isInducing.map_nhds_of_mem _ (mem_interior_iff_mem_nhds.mp m)
  refine ⟨v,rfl,?_⟩
  rw [base,path,← map_map,← map_map,spiral_nhds,a]
  exact h.openMap.map_nhds_eq h.quotient.continuous.continuousAt

theorem fibers {x z : Domain} (e : w.base x = w.base z) :
    ∃ k : ℤ, x = (z.1,z.2+k) := by
  rcases (h.orbit _ _).mp e with p|p
  · obtain ⟨a,k,b⟩ := spiral_eq (w.embed.injective p)
    exact ⟨2*k,Prod.ext a (by push_cast;exact b)⟩
  rw [← w.path_turn] at p
  obtain ⟨a,k,b⟩ := spiral_eq (w.embed.injective p)
  refine ⟨1+2*k,Prod.ext a ?_⟩
  change x.2 = z.2+1+2*k at b
  push_cast
  rwa [← add_assoc]

end Window

theorem access (h : BranchMap r τ K) (a : Standard τ) : Access Kᶜ := by
  intro y m U j
  obtain ⟨w,t⟩ := window h a (not_not.mp m) j
  have e : r '' Set.range w.put ∈ 𝓝 y := by
    rw [← congrArg nhds w.center]
    exact h.openMap.image_mem_nhds w.near
  refine ⟨_,e,?_,w.image ▸ isConnected_range w.continuous⟩
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  exact t z

end Jones.Arborescent.Pillow.Geometry.Comparison
