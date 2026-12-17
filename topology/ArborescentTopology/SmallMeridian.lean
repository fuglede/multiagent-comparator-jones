import ArborescentTopology.EightFactor

/-!
# Arbitrarily small meridian loops about each point of a local branch axis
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
open Periods (Potential PotentialAt Closed)

attribute [local instance] radius_connected

variable {V : Type} [AddCommGroup V] {τ : X → X} {r : X → Y} {K : Set Y}
    {y : Y} {h : BranchMap r τ K} {c : Cochain Y V}

theorem axis_center {z : Block} (w : Window h y) (k : r (w.put z) ∈ K) :
    z.1 = Periods.central := by
  have b : Charts.flip z = z := w.embed.injective ((w.turn _).trans ((h.fixed _).mp k))
  have p := congrArg (fun x : Block => x.1.val.1) b
  have q := congrArg (fun x : Block => x.1.val.2) b
  change -z.1.val.1 = z.1.val.1 at p
  change -z.1.val.2 = z.1.val.2 at q
  exact Subtype.ext (Prod.ext (show z.1.val.1 = 0 by linarith)
    (show z.1.val.2 = 0 by linarith))

def orbitAt (d : Radius) (s : I) (t : I) : Comparison.Domain := ((d,s),t.val)

theorem orbit_cont (d s) : Continuous (orbitAt d s) := by unfold orbitAt;fun_prop

theorem small_loop {z : Block} (w : Window h y) (k : r (w.put z) ∈ K)
    {U : Set Y} (m : U ∈ 𝓝 (r (w.put z))) :
    ∃ d : Radius, ∀ t, w.base (orbitAt d z.2 t) ∈ U := by
  let L (a : I × I) := r (w.put (Comparison.polar ((a.1,z.2),Patch.phase a.2.val)))
  have o : Continuous L := h.quotient.continuous.comp (w.embed.continuous.comp
    (Comparison.polar_continuous.comp ((continuous_fst.prodMk continuous_const).prodMk
      (Patch.phase_quotient.continuous.comp (continuous_subtype_val.comp continuous_snd)))))
  have f (t : I) : L (0,t) = r (w.put z) := by
    apply congrArg r
    apply congrArg w.put
    refine Prod.ext ?_ rfl
    rw [axis_center w k]
    apply Subtype.ext
    simp [Comparison.polar,Patch.contract,Periods.central]
  obtain ⟨O,e,v,q⟩ := mem_nhds_iff.mp m
  have b : ({0} : Set I) ×ˢ (Set.univ : Set I) ⊆ L ⁻¹' O := by
    rintro ⟨s,t⟩ ⟨j,_⟩
    rw [Set.mem_preimage,show s = 0 from j,f]
    exact q
  obtain ⟨W,V,a,_,j,b',t⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (v.preimage o) b
  obtain ⟨l,u,g⟩ := exists_Ico_subset_of_mem_nhds (a.mem_nhds (j (Set.mem_singleton _)))
    ⟨1,zero_lt_one⟩
  obtain ⟨d,r₀,r₁⟩ := exists_between u
  exact ⟨⟨d,r₀⟩,fun s => e (t (show (d,s) ∈ W ×ˢ V from ⟨g ⟨r₀.le,r₁⟩,b' trivial⟩))⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
