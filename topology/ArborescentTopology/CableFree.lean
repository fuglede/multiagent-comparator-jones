import ArborescentTopology.CableComplement

/-!
# Joining any point of the cable complement to the projection pole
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

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

namespace Frame

variable {A B : Frame} {H : Isotopy RoundThree}

theorem twin_range (A : Frame) (r) : range (A.twin r) ⊆ range A.place := by
  rintro _ ⟨⟨_|_,z⟩,rfl⟩
  · exact ⟨core z,rfl⟩
  exact ⟨sideCurve r (-z),rfl⟩

theorem twin_iff (A : Frame) (r) (z : Normal) :
    A.place z ∈ range (A.twin r) ↔ z.2 = 0 ∨ z.2 = (r,0) := by
  constructor
  · rintro ⟨⟨_|_,x⟩,e⟩
    · exact .inl (congrArg Prod.snd (A.embedding.injective (show A.place (core x) = _ from e)).symm)
    exact .inr (congrArg Prod.snd
      (A.embedding.injective (show A.place (sideCurve r (-x)) = _ from e)).symm)
  rintro (t|t)
  · exact ⟨(false,z.1),congrArg A.place (Prod.ext rfl t.symm : core z.1 = z)⟩
  refine ⟨(true,-z.1),?_⟩
  change A.place (sideCurve r (- -z.1)) = _
  rw [neg_neg]
  exact congrArg A.place (Prod.ext rfl t.symm)

theorem slit_iff (z : Plane) : z ∈ slit r ↔ ¬ (z = 0 ∨ z = (r,0)) := by
  rcases z with ⟨x,y⟩
  change (y = 0 → x ≠ 0 ∧ x ≠ r) ↔ ¬ ((x,y) = (0,0) ∨ (x,y) = (r,0))
  simp only [Prod.mk.injEq]
  tauto

theorem connected (A : Frame) (k : 0 < r) : IsPathConnected (range (A.twin r))ᶜ := by
  apply exterior_connected (isCompact_range (A.twin_cont r)).isClosed.isOpen_compl
    A.embedding.isOpen_range (by
      ext x
      exact iff_of_true (or_iff_not_imp_left.mpr fun t => A.twin_range r (not_not.mp t)) (mem_univ _))
  have g : (range (A.twin r))ᶜ ∩ range A.place = A.place '' (univ ×ˢ slit r) := by
    ext x
    constructor
    · rintro ⟨p,z,rfl⟩
      exact ⟨z,⟨mem_univ _,(slit_iff _).mpr (mt (A.twin_iff _ _).mpr p)⟩,rfl⟩
    rintro ⟨z,a,rfl⟩
    exact ⟨mt (A.twin_iff _ _).mp ((slit_iff _).mp a.2),z,rfl⟩
  rw [g]
  exact (isPathConnected_univ.prod (slit_connected k)).image A.embedding.continuous

theorem free (A : Frame) (k : 0 < r) {x : RoundThree} (h : x ∈ freeSpace (A.twin r)) :
    JoinedIn (freeSpace (A.twin r)) Brown.north x := by
  by_cases g : x = Brown.north
  · subst x
    exact .refl h
  let a := Brown.projectPt x
  have l : Brown.embedPt a = x := Brown.embed_project _ g
  have b : a ∈ (range (A.twin r))ᶜ := by
    rintro ⟨y,d⟩
    exact h ⟨y,(congrArg Brown.embedPt d).trans l⟩
  obtain ⟨z,_,p⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (A.twin_cont r).fst.fst.continuousOn
  let c : Space := (((A.twin r z).1.1 + 1,0),0)
  have f : c.1 ∉ range (Prod.fst ∘ A.twin r) := by
    rintro ⟨i,e⟩
    have d : (A.twin r i).1.1 = (A.twin r z).1.1 + 1 := congrArg Prod.fst e
    have u : (A.twin r i).1.1 ≤ (A.twin r z).1.1 := p (mem_univ i)
    linarith
  have u : c ∈ (range (A.twin r))ᶜ := by
    rintro ⟨i,e⟩
    exact f ⟨i,congrArg Prod.fst e⟩
  have m : Brown.embedPt '' (range (A.twin r))ᶜ ⊆ freeSpace (A.twin r) := by
    rintro _ ⟨y,d,rfl⟩ ⟨i,e⟩
    exact d ⟨i,north_chart_inj e⟩
  have v := ((A.connected k).joinedIn _ u _ b).map north_chart.continuousOn
  have t := (vertical_path f).symm.trans (v.mono m)
  rwa [l] at t

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
