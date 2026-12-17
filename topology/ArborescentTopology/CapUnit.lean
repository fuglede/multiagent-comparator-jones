import ArborescentTopology.CapPeriod

/-!
# For spanning transport the closing meridian has exponent one up to sign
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

open Comparison
open Direct (halves polarBlock polar_axis polar_skin)
attribute [local instance] radius_connected
attribute [local irreducible] Ball.pt hem polarBlock


variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

open Periods (PotentialAt)
variable {a : Cochain Ball (Motion T)} {F : Lift → Motion T} {g : Motion T}
    {A : Set Ball} {d : Cochain RoundThree (Motion T)}

theorem Wound.modular (w : Wound a F g) :
    ∃ f, ∀ x ∉ rays, PotentialAt (modulo g.power.natAbs a) f x := by
  let n := g.power.natAbs
  let q := fun z => ((F z).power : ZMod n)
  have e : (g.power : ZMod n) = 0 := by
    dsimp only [n]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
  have v (z k) : q (step z k) = q z := by
    simp only [q,w.period,Motion.power_mul,Motion.power_pow,Int.cast_add,Int.cast_mul,e,
      zero_mul,add_zero]
  obtain ⟨f,t⟩ := descend_wind v
  have b (z) : f (wind z) = q z := congrFun t z
  refine ⟨f,fun x k => ?_⟩
  obtain ⟨z,rfl⟩ := wind_range.mpr k
  unfold PotentialAt
  rw [← wind_nhds,eventually_map]
  filter_upwards [w.read z] with y m
  rw [b,b]
  change ((pull a wind z y).power : ZMod n) = ((F y).power : ZMod n) - (F z).power
  rw [← m,Motion.power_mul,Int.cast_add,add_sub_cancel_right]

theorem cap_near {x : Ball} (k : x ∉ Ball.edge) : Set.range (hemi true) ∈ 𝓝 (hemi true x) := by
  have t : hemi true x ∉ Set.range (hemi false) := by
    rintro ⟨y,e⟩
    exact k ((mem_edge x).mpr ((hemi_eq.mp e.symm).2.resolve_left (by decide)))
  have a := (isCompact_range (hemi_embed false).continuous).isClosed.isOpen_compl.mem_nhds t
  filter_upwards [a] with z d
  exact (split_spans z).resolve_left d

theorem cap_regular {V : Type} [AddCommGroup V] {c : Cochain RoundThree V}
    (j : StandardNear A poles) {f : Ball → V}
    (b : ∀ x ∉ rays, PotentialAt (pull c (hemi true)) f x) :
    ∃ y ∈ Direct.halves A rays, RegularAt (Direct.halves A rays) c y := by
  let x := pt 0 (mark (false,false))
  have p : x ∈ rays := ⟨false,0,rfl⟩
  have u : x ∉ Ball.edge := by
    change level (pt _ _) ≠ 1
    rw [level_pt]
    exact zero_ne_one
  let g := Function.extend (hemi true) f (fun _ => 0)
  have v (z) : g (hemi true z) = f z := (hemi_embed true).injective.extend_apply _ _ _
  refine ⟨hemi true x,.inr ⟨x,p,rfl⟩,g,?_⟩
  unfold Germ
  rw [← (hemi_embed true).isInducing.map_nhds_of_mem _ (cap_near u),eventually_map]
  filter_upwards [((show IsClosed Ball.edge from isClosed_eq level_continuous continuous_const).isOpen_compl).mem_nhds u] with z a
  intro t
  unfold PotentialAt
  rw [← (hemi_embed true).isInducing.map_nhds_of_mem _ (cap_near a),eventually_map]
  filter_upwards [b z (mt (right_piece j radial_edge _).mpr t)] with y h
  rw [v,v]
  exact h

theorem Wound.unit (w : Wound (pull d (hemi true)) F g) (j : StandardNear A poles)
    (s : Spanning (Direct.halves A rays) d) (t : Away (Direct.halves A rays) d)
    (q : Direct.AdmissibleCover (Direct.halves A rays)) (i : IsPreconnected (Direct.halves A rays)) :
    V.UnitVal g.power := by
  obtain ⟨f,h⟩ := w.modular
  obtain ⟨y,u,v⟩ := cap_regular (c := modulo g.power.natAbs d) j h
  have n := s.nonzero t q i u v
  simpa [V.UnitVal] using Int.natAbs_eq_iff.mp n

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
