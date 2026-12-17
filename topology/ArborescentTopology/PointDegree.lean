import ArborescentTopology.Bearing

/-!
# A circle coordinate separating any two punctures
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

def point (q : Boundary) (x : Plane) := (plane q x).val

theorem point_open (q) : IsOpenEmbedding (point q) :=
  (isOpen_compl_singleton (x := q)).isOpenEmbedding_subtypeVal.comp
    (plane q).isOpenEmbedding

def coords (q) := Function.invFun (point q)

theorem coords_point (q u) : coords q (point q u) = u :=
  Function.leftInverse_invFun (point_open q).injective u

theorem point_coords (h : x ≠ q) : point q (coords q x) = x := by
  obtain ⟨u,e⟩ := (plane q).surjective ⟨x,h⟩
  have t : point q u = x := congrArg Subtype.val e
  rw [← t,coords_point]

theorem coords_cont (h : x ≠ q) : ContinuousAt (coords q) x := by
  rw [← point_coords h,← (point_open q).continuousAt_iff,show coords q ∘ point q = id from
    funext (coords_point q)]
  exact continuousAt_id

def wind (q p x : Boundary) : Angle := arg (coords q x - coords q p)

attribute [local irreducible] coords arg

theorem wind_cont (a : p ≠ q) (b : x ≠ q) (d : x ≠ p) : ContinuousAt (wind q p) x := by
  have e : coords q x - coords q p ≠ 0 := sub_ne_zero.mpr fun j =>
    d ((point_coords b).symm.trans ((congrArg (point q) j).trans (point_coords a)))
  exact (arg_cont e).comp (f := fun z => coords q z - coords q p) ((coords_cont b).sub continuousAt_const)

theorem small_loop (a : p ≠ q) (h : U ∈ 𝓝 p) :
    ∃ γ : Angle → Boundary, Continuous γ ∧ ∀ z, γ z ∈ U ∧ γ z ≠ p ∧ wind q p (γ z) = z := by
  let f (z : ℝ × Angle) := point q (coords q p + ray z.1 z.2)
  have c : Continuous f := (point_open q).continuous.comp (continuous_const.add ray_cont)
  have d : ({0} : Set ℝ) ×ˢ (Set.univ : Set Angle) ⊆ f ⁻¹' interior U := by
    rintro ⟨r,z⟩ ⟨(rfl : r = 0),_⟩
    have j : ray 0 z = 0 := by simp [ray]
    change point q (_ + ray 0 z) ∈ interior U
    rw [j,add_zero,point_coords a]
    exact mem_interior_iff_mem_nhds.mpr h
  obtain ⟨s,t,b,_,m,l,e⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.preimage c) d
  have v : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ s := mem_nhdsWithin_of_mem_nhds
    (b.mem_nhds (m (Set.mem_singleton _)))
  obtain ⟨r,w,u⟩ := (v.and self_mem_nhdsWithin).exists
  refine ⟨fun z => f (r,z),c.comp (continuous_const.prodMk continuous_id),fun z =>
    ⟨interior_subset (e (a := (r,z)) ⟨w,l (Set.mem_univ _)⟩),?_,?_⟩⟩
  · intro j
    have m : coords q p + ray r z = coords q p :=
      (coords_point q _).symm.trans (congrArg (coords q) j)
    exact ray_ne u z (add_eq_left.mp m)
  simp only [wind,f,coords_point,add_sub_cancel_left]
  exact arg_ray u z

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
