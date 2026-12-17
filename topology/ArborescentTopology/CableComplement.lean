import ArborescentTopology.CableOverlap

/-!
# The complement of the two axes inside and outside the tube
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

variable {r s : ℝ}

def slit (r : ℝ) : Set Plane := {x | x.2 = 0 → x.1 ≠ 0 ∧ x.1 ≠ r}

theorem vertical_clear {x : ℝ} (p : x ≠ 0) (q : x ≠ r) (y z : ℝ) :
    JoinedIn (slit r) (x,y) (x,z) := by
  let L : Set Plane := {x} ×ˢ univ
  have t : IsPathConnected L := ((convex_singleton (𝕜:=ℝ) x).prod convex_univ).isPathConnected
    ⟨(x,0),rfl,mem_univ _⟩
  refine (t.joinedIn (x,y) ⟨rfl,mem_univ _⟩ (x,z) ⟨rfl,mem_univ _⟩).mono ?_
  rintro ⟨a,b⟩ ⟨e,_⟩ _
  have g : a = x := e
  exact g.symm ▸ And.intro p q

theorem horizontal_clear {y : ℝ} (p : y ≠ 0) (x z : ℝ) :
    JoinedIn (slit r) (x,y) (z,y) := by
  let L : Set Plane := univ ×ˢ {y}
  have t : IsPathConnected L := (convex_univ.prod (convex_singleton (𝕜:=ℝ) y)).isPathConnected
    ⟨(0,y),mem_univ _,rfl⟩
  refine (t.joinedIn (x,y) ⟨mem_univ _,rfl⟩ (z,y) ⟨mem_univ _,rfl⟩).mono ?_
  rintro ⟨a,b⟩ ⟨_,e⟩ v
  exact (p ((show b = y from e).symm.trans v)).elim

theorem slit_connected (k : 0 < r) : IsPathConnected (slit r) := by
  have h : (-1:ℝ) ≠ r := by linarith
  refine ⟨(-1,1),fun e => (one_ne_zero e).elim,?_⟩
  rintro ⟨x,y⟩ m
  by_cases a : y = 0
  · exact (horizontal_clear one_ne_zero _ _).trans (vertical_clear (m a).1 (m a).2 _ _)
  exact (vertical_clear (by norm_num) h _ _).trans (horizontal_clear a _ _)

theorem exterior_connected {U V : Set Space} (u : IsOpen U) (v : IsOpen V)
    (w : U ∪ V = univ) (p : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨x,h,g⟩ := p
  refine ⟨x,h.1,fun y b => ?_⟩
  by_contra t
  let T := pathComponentIn U y
  have d : Disjoint T V := by
    refine Set.disjoint_left.mpr fun z a c => t ?_
    exact ((g ⟨pathComponentIn_subset a,c⟩).mono inter_subset_left).trans (JoinedIn.symm a)
  have l : IsOpen Tᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro z f
    rcases (show z ∈ U ∪ V from w.symm ▸ mem_univ z) with r|r
    · exact ⟨_,fun i a k => f ((show JoinedIn U y i from k).trans (JoinedIn.symm a)),
        u.pathComponentIn z,JoinedIn.refl r⟩
    exact ⟨V,fun _ a k => Set.disjoint_left.mp d k a,v,r⟩
  have e := (show IsClopen T from ⟨isOpen_compl_iff.mp l,u.pathComponentIn y⟩).eq_univ
    ⟨y,JoinedIn.refl b⟩
  exact Set.disjoint_left.mp d (e.symm ▸ mem_univ x) h.2

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
