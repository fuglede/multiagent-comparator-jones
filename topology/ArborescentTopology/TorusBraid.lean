import ArborescentTopology.ThreeOrbit

/-!
# A closed rotating braid is the (3,5) curve on the product torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Direct (torus torusCurve)

theorem orbit_on_torus (s : I) (i : Pin) :
    torus (around s,ray (5*(s:ℝ)) i) ∈ torusCurve 3 5 := by
  refine ⟨(2*(s:ℝ) - 2*place i)/3,congrArg torus ?_⟩
  apply Prod.ext <;> apply phase_iff.mpr <;> cases i
  · exact ⟨1,by norm_num [place]⟩
  · exact ⟨0,by norm_num [place]⟩
  · exact ⟨-1,by norm_num [place];ring⟩
  · exact ⟨2,by norm_num [place];ring⟩
  · exact ⟨0,by norm_num [place];ring⟩
  exact ⟨-2,by norm_num [place];ring⟩

theorem residue (k : ℤ) : ∃ (i : Pin) (n : ℤ), 5*(k:ℝ) = place i + 3*n := by
  rcases (show 5*k = -1+3*((5*k+1)/3) ∨ 5*k = 3*((5*k+1)/3) ∨
      5*k = 1+3*((5*k+1)/3) by omega) with u|u|u
  · exact ⟨.low,(5*k+1)/3,by rw [place];exact_mod_cast u⟩
  · exact ⟨.centerPin,(5*k+1)/3,by rw [place,zero_add];exact_mod_cast u⟩
  exact ⟨.high,(5*k+1)/3,by rw [place];exact_mod_cast u⟩

theorem torus_in_orbit (u : ℝ) :
    ∃ (s : I) (i : Pin), (around s,ray (5*(s:ℝ)) i) = line ⟨3,5⟩ ⟨0,0⟩ u := by
  obtain ⟨s,e⟩ := around_onto (phase (u*3))
  obtain ⟨k,v⟩ := phase_iff.mp e.symm
  obtain ⟨i,n,w⟩ := residue k
  refine ⟨s,i,Prod.ext ?_ ?_⟩
  · simpa only [line,wrap,Prod.map_fst,Int.cast_ofNat,Int.cast_zero,add_zero] using e
  apply phase_iff.mpr
  exact ⟨-n,by push_cast;linarith⟩

theorem rotating_pair : Pairs (closedBraid five) (torusCurve 3 5) := by
  obtain ⟨e,j⟩ := product_book
  refine ⟨e,?_⟩
  rw [closed_range]
  ext x
  constructor
  · rintro ⟨_,⟨t,i,rfl⟩,rfl⟩
    rw [five,orbit,point_disk,j]
    exact orbit_on_torus t i
  rintro ⟨u,rfl⟩
  obtain ⟨t,i,k⟩ := torus_in_orbit u
  exact ⟨_,⟨t,i,rfl⟩,by rw [five,orbit,point_disk,j,k];rfl⟩

end Jones.Arborescent.Pillow.Geometry.Weave
