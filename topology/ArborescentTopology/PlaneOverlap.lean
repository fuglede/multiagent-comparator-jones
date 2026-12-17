import ArborescentTopology.CableBearing

/-!
# Paths in the two members of an open cover of the plane
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open Winding

variable {U V W : Set Plane} {x y : Plane} {g h : Plane → ℝ}

theorem component_closure (u : IsOpen U) (t : x ∈ closure (pathComponentIn U y))
    (h : x ∈ U) : x ∈ pathComponentIn U y := by
  obtain ⟨z,a,b⟩ := mem_closure_iff.mp t _ (u.pathComponentIn x) (JoinedIn.refl h)
  exact (show JoinedIn U y z from b).trans (JoinedIn.symm a)

theorem frontier_off (u : IsOpen U) (t : x ∈ frontier (pathComponentIn U y)) : x ∉ U := by
  rw [(u.pathComponentIn _).frontier_eq] at t
  exact fun h => t.2 (component_closure u t.1 h)

theorem join_lifts (p : JoinedIn U x y) (a : ContinuousOn g U) (b : ContinuousOn h U)
    (w : ∀ z, phase (g z) = phase (h z)) :
    g y - h y = g x - h x := by
  let F := g ∘ p.somePath
  let J := h ∘ p.somePath
  have t : Continuous F := a.comp_continuous p.somePath.continuous p.somePath_mem
  have v : Continuous J := b.comp_continuous p.somePath.continuous p.somePath_mem
  have l (s : I) : phase (F s - J s) = phase 0 := by
    change phase (F s) - phase (J s) = 0
    exact sub_eq_zero.mpr (w _)
  have e : (fun s => F s - J s) = fun _ => F 0 - J 0 :=
    circle_cover.eq_of_comp_eq (t.sub v) continuous_const
      (funext fun s => (l s).trans (l 0).symm) 0 rfl
  simpa [F,J] using congrFun e 1

theorem plane_lifts (a : IsOpen U) (b : IsOpen V) (w : U ∪ V = univ)
    (p : ContinuousOn g U) (q : ContinuousOn h V) (d : ∀ z, phase (g z) = phase (h z)) :
    ∃ k : Plane → ℝ, Continuous k ∧ ∀ z, phase (k z) = phase (g z) := by
  have t : Continuous (phase ∘ g) := by
    rw [← continuousOn_univ,← w,continuousOn_union_iff_of_isOpen a b]
    exact ⟨phase_quotient.continuous.comp_continuousOn p,
      (phase_quotient.continuous.comp_continuousOn q).congr (fun z _ => d z)⟩
  exact plane_log t

theorem overlap_paths (a : IsOpen U) (b : IsOpen V) (w : U ∪ V = univ)
    (p : JoinedIn U x y) (q : JoinedIn V x y) : JoinedIn (U ∩ V) x y := by
  let W := pathComponentIn (U ∩ V) x
  have t : Disjoint Vᶜ Uᶜ := by
    refine Set.disjoint_left.mpr fun z c d => ?_
    exact (show z ∈ U ∪ V from w.symm ▸ mem_univ z).elim d c
  obtain ⟨f,l,r,_⟩ := exists_continuous_zero_one_of_isClosed b.isClosed_compl a.isClosed_compl t
  let g (z) := if z ∈ W then 2 * f z else (0 : ℝ)
  let h (z) := if z ∈ W then 2 * f z - 2 else (0 : ℝ)
  have c : ContinuousOn g U := by
    refine ContinuousOn.if (fun z k => ?_) (continuous_const.mul f.continuous).continuousOn
      continuousOn_const
    have e : f z = 0 := l (fun s => frontier_off (a.inter b) k.2 ⟨k.1,s⟩)
    rw [e,mul_zero]
  have u : ContinuousOn h V := by
    refine ContinuousOn.if (fun z k => ?_)
      ((continuous_const.mul f.continuous).sub continuous_const).continuousOn continuousOn_const
    have e : f z = 1 := r (fun s => frontier_off (a.inter b) k.2 ⟨s,k.1⟩)
    rw [e,mul_one,sub_self]
  have m (z) : phase (g z) = phase (h z) := by
    unfold g h
    split
    · exact phase_iff.mpr ⟨1,by norm_num⟩
    rfl
  obtain ⟨k,d,e⟩ := plane_lifts a b w c u m
  have j := join_lifts p d.continuousOn c e
  have n := join_lifts q d.continuousOn u fun z => (e z).trans (m z)
  have s : x ∈ W := JoinedIn.refl ⟨p.source_mem,q.source_mem⟩
  change y ∈ W
  by_contra v
  simp only [g,h,ite_true,ite_false,v,s] at j n
  linarith

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
