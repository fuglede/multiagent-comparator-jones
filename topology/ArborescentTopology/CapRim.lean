import ArborescentTopology.CapUnit

/-!
# The lifted boundary of a diameter complement is connected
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


variable {a : Cochain Ball G} {F : Lift → G} {g : G}

variable {D : Type} [Group D] {φ : G →* D} {H : Subgroup D} {f : Ball → D}

open scoped Classical

def fringe := wind ⁻¹' Ball.edge

theorem fringe_start : Comparison.start ∈ fringe := (wind_edge _).mpr (.inl rfl)

theorem fringe_connected : PreconnectedSpace fringe := by
  let d : Radius := ⟨1,show (0:I) < 1 from zero_lt_one⟩
  let L : Set (Radius × I) := ({d} : Set Radius) ×ˢ Set.univ
  let J (s : I) := (Set.univ : Set Radius) ×ˢ ({s} : Set I)
  have e : fringe = (L ∪ J 0 ∪ J 1) ×ˢ (Set.univ : Set ℝ) := by
    ext z
    change wind z ∈ Ball.edge ↔ _
    rw [wind_edge]
    simp only [L,J,Set.mem_prod,Set.mem_univ,Set.mem_union,Set.mem_singleton_iff,
      and_true,true_and,or_assoc]
    exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ Iff.rfl
  have b : IsPreconnected L := isPreconnected_singleton.prod isPreconnected_univ
  have v (s) : IsPreconnected (J s) := isPreconnected_univ.prod isPreconnected_singleton
  rw [← isPreconnected_iff_preconnectedSpace,e]
  have t := IsPreconnected.union (s := L) (t := J 0) (d,0) ⟨rfl,trivial⟩ ⟨trivial,rfl⟩ b (v 0)
  exact (IsPreconnected.union (s := L ∪ J 0) (t := J 1) (d,1) (Or.inl ⟨rfl,trivial⟩) ⟨trivial,rfl⟩ t (v 1)).prod
    isPreconnected_univ

def projectRim (z : fringe) : Boundary := Function.invFun (pt 1) (wind z.val)

theorem rim_coord (z : fringe) : pt 1 (projectRim z) = wind z.val :=
  Function.invFun_eq ((mem_edge _).mp z.prop)

theorem projectRim_cont : Continuous projectRim := by
  apply edge_embedding.isInducing.continuous_iff.mpr
  rw [show pt 1 ∘ projectRim = wind ∘ Subtype.val from funext rim_coord]
  exact wind_cont.comp continuous_subtype_val

theorem Wound.rim (w : Wound a F g) (b : Reduce poles (pull a (pt 1)) φ H (f ∘ pt 1))
    {x y : Lift} (u : x ∈ fringe) (v : y ∈ fringe) :
    (f (wind y))⁻¹ * (φ (F y * (F x)⁻¹) * f (wind x)) ∈ H := by
  have := fringe_connected
  have d := b.restrict projectRim_cont (B := ∅) (by
    intro z _ k
    have t := (rays_pt one_ne_zero (projectRim z)).mpr k
    rw [rim_coord] at t
    exact wind_out _ t)
  change Reduce ∅ (pull a (pt 1 ∘ projectRim)) φ H (f ∘ pt 1 ∘ projectRim) at d
  rw [show pt 1 ∘ projectRim = wind ∘ Subtype.val from funext rim_coord] at d
  have t : Trivial (∅ : Set fringe) (pull a (wind ∘ Subtype.val)) (F ∘ Subtype.val) :=
    fun z _ => w.read.pullback continuous_subtype_val z
  exact d.along (by rw [Set.compl_empty];exact isPreconnected_univ) t
    (x := ⟨x,u⟩) (y := ⟨y,v⟩) (Set.notMem_empty _) (Set.notMem_empty _)

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
