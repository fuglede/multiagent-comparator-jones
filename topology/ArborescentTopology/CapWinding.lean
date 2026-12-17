import ArborescentTopology.MeridianUnit

/-!
# Unwinding the complement of the two radii in a closing ball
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

abbrev Lift := Comparison.Domain

def wind := polarBlock.symm ∘ spiral

theorem wind_cont : Continuous wind := polarBlock.symm.continuous.comp spiral_continuous

theorem wind_nhds (z) : map wind (𝓝 z) = 𝓝 (wind z) := by
  rw [wind,← map_map,spiral_nhds,Homeomorph.map_nhds_eq]
  rfl

theorem wind_range {x : Ball} : x ∈ Set.range wind ↔ x ∉ rays := by
  rw [← polar_axis]
  have y : x ∈ Set.range wind ↔ polarBlock x ∈ Set.range spiral := by
    exact exists_congr fun z => polarBlock.symm_apply_eq
  rw [y,spiral_range]
  generalize polarBlock x = z
  apply not_congr
  constructor
  · intro h
    have d := congrArg (fun x : Block => x.1.val) h
    change -z.1.val = z.1.val at d
    have t : z.1.val = 0 := by
      have v := congrArg Prod.fst d
      have u := congrArg Prod.snd d
      change -z.1.val.1 = z.1.val.1 at v
      change -z.1.val.2 = z.1.val.2 at u
      exact Prod.ext (show z.1.val.1 = 0 by linarith) (show z.1.val.2 = 0 by linarith)
    exact ⟨z.2,Prod.ext (Subtype.ext t.symm) rfl⟩
  rintro ⟨s,rfl⟩
  simp [Charts.flip,oppositeDisk,Direct.axis,Periods.central]

theorem wind_out (z) : wind z ∉ rays := wind_range.mp ⟨_,rfl⟩

def step (z : Lift) (k : ℤ) : Lift := (z.1,z.2+2*k)

theorem step_cont (k : ℤ) : Continuous (fun z => step z k) := by unfold step;fun_prop

theorem wind_eq {x y : Lift} : wind x = wind y ↔ ∃ k, x = step y k := by
  simp only [wind,Function.comp_apply,polarBlock.symm.injective.eq_iff]
  constructor
  · intro h
    obtain ⟨a,k,t⟩ := spiral_eq h
    exact ⟨k,Prod.ext a t⟩
  rintro ⟨k,rfl⟩
  have b : Patch.phase (step y k).2 = Patch.phase y.2 := Patch.phase_iff.mpr ⟨k,rfl⟩
  rw [spiral,spiral,b]
  rfl

theorem wind_step (z k) : wind (step z k) = wind z := wind_eq.mpr ⟨k,rfl⟩

theorem wind_edge (z : Lift) : wind z ∈ Ball.edge ↔
    z.1.1.val = 1 ∨ z.1.2 = 0 ∨ z.1.2 = 1 := by
  rw [← polar_skin,wind,Function.comp_apply,Homeomorph.apply_symm_apply,Direct.Skin,
    spiral,Comparison.polar_radius]
  exact or_congr ⟨fun a => Subtype.ext a,fun a => congrArg Subtype.val a⟩ Iff.rfl

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
