import ArborescentTopology.PlaneOverlap

/-!
# A horizontal period inside an overlap of two periodic open sets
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

def across (z : Plane) : Plane := (z.1+2,z.2)

def back (z : Plane) : Plane := (z.1-2,z.2)

theorem across_cont : Continuous across := (continuous_fst.add continuous_const).prodMk continuous_snd

theorem back_cont : Continuous back := (continuous_fst.sub continuous_const).prodMk continuous_snd

def Stable (U : Set Plane) := ∀ z, across z ∈ U ↔ z ∈ U

theorem Stable.backwards (p : Stable U) (x) : back x ∈ U ↔ x ∈ U := by
  rw [← p (back x)]
  simp [across,back]

theorem Stable.join (t : Stable U) (h : JoinedIn U x (across x))
    (p : JoinedIn U x y) : JoinedIn U y (across y) :=
  p.symm.trans (h.trans ((p.map across_cont.continuousOn).mono
    (by rintro _ ⟨z,l,rfl⟩;exact (t _).mpr l)))

theorem Stable.component (t : Stable U) (h : JoinedIn U x (across x)) :
    Stable (pathComponentIn U x) := by
  intro z
  constructor
  · intro j
    have q := (h.symm.trans j).map back_cont.continuousOn
    have k := q.mono (show back '' U ⊆ U by
      rintro _ ⟨y,l,rfl⟩
      exact (t.backwards _).mpr l)
    have w (z) : back (across z) = z := by simp [back,across]
    rwa [w,w] at k
  intro j
  exact JoinedIn.trans j (t.join h j)

theorem meets_left (a : IsOpen U) (b : IsOpen V) (w : U ∪ V = univ) (p : U.Nonempty) (q : y ∈ V) :
    ∃ z ∈ U, JoinedIn V y z := by
  by_contra! h
  have g : IsClosed (pathComponentIn V y) := by
    refine isClosed_of_closure_subset (fun x k => component_closure b k ?_)
    have f : pathComponentIn V y ⊆ Uᶜ := fun z hz d => h z d hz
    exact (show x ∈ U ∪ V from w.symm ▸ mem_univ x).resolve_left
      (closure_minimal f a.isClosed_compl k)
  have a := (show IsClopen (pathComponentIn V y) from ⟨g,b.pathComponentIn y⟩).eq_univ ⟨y,JoinedIn.refl q⟩
  obtain ⟨z,l⟩ := p
  exact h z l (show z ∈ pathComponentIn V y from a.symm ▸ mem_univ z)

theorem connected_bridge (a : IsOpen U) (b : IsOpen V) (w : U ∪ V = univ)
    (u : Stable U) (v : Stable V) (p : JoinedIn U x (across x))
    (q : JoinedIn V y (across y)) :
    ∃ z, JoinedIn (U ∩ V) z (across z) := by
  let T := pathComponentIn U x
  let B := Tᶜ ∪ V
  have t := u.component p
  have l : IsOpen B := by
    have e : B = (closure T)ᶜ ∪ V := by
      refine Subset.antisymm ?_ (union_subset_union (compl_subset_compl.mpr subset_closure)
        Subset.rfl)
      rintro i (h|h)
      · by_cases d : i ∈ U
        · exact .inl (fun g => h (component_closure a g d))
        exact .inr ((show i ∈ U ∪ V from w.symm ▸ mem_univ i).resolve_left d)
      exact .inr h
    rw [e]
    exact isClosed_closure.isOpen_compl.union b
  have m : Stable B := fun z => or_congr (not_congr (t z)) (v z)
  have f : T ∪ B = univ := by simp [B,← union_assoc]
  have r := a.pathComponentIn x
  obtain ⟨z,k,j⟩ := meets_left r l f ⟨x,JoinedIn.refl p.source_mem⟩
    (show y ∈ B from .inr q.source_mem)
  have d : JoinedIn T z (across z) := by
    have e := t z
    exact (isPathConnected_pathComponentIn p.source_mem).joinedIn _ k _ (e.mpr k)
  refine ⟨z,(overlap_paths r l f d
    (m.join (q.mono subset_union_right) j)).mono ?_⟩
  exact fun _ h => ⟨pathComponentIn_subset h.1,h.2.resolve_left (not_not.mpr h.1)⟩

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
