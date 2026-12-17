import ArborescentTopology.ProjectMotion

/-!
# Moving the image of a compact planar lift into any dense open subset of the torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {r : ℝ} {H F : Set Plane} {K V : Set Torus} {x : Plane}

theorem avoid_boundary (i : InjOn wrap H) (f : Filled (connectedComponentIn H x) F)
    (s : K ⊆ wrap '' interior H) :
    Disjoint (wrap '' F) (K \ wrap '' interior F) := by
  apply disjoint_left.mpr
  rintro _ ⟨y,h,rfl⟩ ⟨k,b⟩
  have t : y ∈ connectedComponentIn H x :=
    f.rim (by rw [f.compact.isClosed.frontier_eq];exact ⟨h,fun v => b ⟨y,v,rfl⟩⟩)
  obtain ⟨z,l,e⟩ := s k
  obtain rfl : z = y := i (interior_subset l) (connectedComponentIn_subset _ _ t) e
  have u := interior_component l
  rw [← connectedComponentIn_eq t] at u
  exact b ⟨_,interior_mono f.inside u,rfl⟩

theorem shrink_components (d : 0 < r) (g : Tiled r H) (m : IsCompact H) (i : InjOn wrap H)
    (o : IsOpen V) (q : Dense V) {R : Set (Set Plane)} (h : R.Finite)
    (v : R ⊆ connectedComponentIn H '' H)
    (k : IsCompact K) (s : K ⊆ wrap '' interior H) (p : K ⊆ wrap '' ⋃₀ R) :
    ∃ e : Torus ≃ₜ Torus, MapsTo e K V := by
  induction R,h using Set.Finite.induction_on generalizing K with
  | empty =>
    rw [sUnion_empty,image_empty] at p
    exact ⟨.refl _,fun _ t => (p t).elim⟩
  | @insert A R a b ih =>
    obtain ⟨x,l,rfl⟩ := v (mem_insert A R)
    have c : IsConnected (connectedComponentIn H x) :=
      ⟨⟨x,mem_connectedComponentIn l⟩,isPreconnected_connectedComponentIn⟩
    obtain ⟨F,z⟩ := fill (compact_component m l) c
    let B := K \ wrap '' interior F
    have j : IsClosed B := k.isClosed.sdiff (wrap_quotient.isOpenMap _ isOpen_interior)
    have w := avoid_boundary i z s
    have t : B ⊆ wrap '' ⋃₀ R := by
      intro y u
      obtain ⟨p,h,rfl⟩ := p u.1
      rw [sUnion_insert] at h
      exact ⟨p,h.resolve_left (fun f => disjoint_left.mp w ⟨p,z.inside f,rfl⟩ u),rfl⟩
    obtain ⟨e,u⟩ := ih ((subset_insert _ _).trans v) j.isCompact (sdiff_subset.trans s) t
    obtain ⟨f,y,n⟩ := project_shrink z.compact (z.inj c (i.mono (connectedComponentIn_subset _ _)))
      (z.shrink d (g.component x)) j w (o.preimage e.continuous) (q.preimage e.isOpenMap)
    refine ⟨f.trans e,fun x a => ?_⟩
    by_cases h : x ∈ wrap '' interior F
    · exact y (image_mono interior_subset h)
    rw [Homeomorph.trans_apply,n x ⟨a,h⟩]
    exact u ⟨a,h⟩

theorem move_planar (t : Planar K) (o : IsOpen V) (q : Dense V) :
    ∃ e : Torus ≃ₜ Torus, MapsTo e K V := by
  obtain ⟨D,k,j,rfl⟩ := t
  obtain ⟨U,u,p,i⟩ := injective_near k j
  obtain ⟨r,d,H,m,g,n,b⟩ := tiled_near k u p
  apply shrink_components d g m (i.mono b) o q (g.finite_components d m)
    Subset.rfl (k.image wrap_quotient.continuous) (image_mono n)
  apply image_mono
  intro x v
  have t := interior_subset (n v)
  exact ⟨_,⟨x,t,rfl⟩,mem_connectedComponentIn t⟩

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
