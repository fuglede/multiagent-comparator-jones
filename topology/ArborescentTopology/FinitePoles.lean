import ArborescentTopology.IsolatedZeros

/-!
# Extension of angular data outside a finite set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {S T : Set ℝ} {D E : Set Plane}

theorem arg_vector (a : Angle) : arg (vector a) = a := by
  have b : vector a ≠ 0 := by
    intro h
    have := vector_unit a
    rw [h] at this
    norm_num [SumBall.norm] at this
  apply vector_inj
  rw [arg_eq b,unitVec,vector_unit,div_one,div_one]

/-- Tietze extension followed by a perturbation away from the closed
set leaves only finitely many singularities. -/
theorem finite_poles (d : IsCompact D) {f : Plane → Angle} (a : ContinuousOn f D) :
    ∃ (E : Set Plane) (g : Plane → Angle), E.Finite ∧ Disjoint D E ∧
      ContinuousOn g Eᶜ ∧ Set.EqOn g f D := by
  have b : Continuous (vector ∘ D.domRestrict f) := vector_cont.comp a.domRestrict
  have k := d.isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨u,h⟩ := ContinuousMap.exists_extension k (⟨_,b.fst⟩ : C(D,ℝ))
  obtain ⟨v,j⟩ := ContinuousMap.exists_extension k (⟨_,b.snd⟩ : C(D,ℝ))
  let p (x) := (u x,v x)
  have l (x) (m : x ∈ D) : p x = vector (f x) :=
    Prod.ext (DFunLike.congr_fun h ⟨x,m⟩) (DFunLike.congr_fun j ⟨x,m⟩)
  obtain ⟨g,c,w,r⟩ := finite_zeros d (u.continuous.prodMk v.continuous) (fun x m =>
    show SumBall.norm (p x) = 1 by rw [l x m,vector_unit])
  have e (x) (m : x ∈ D) : g x = vector (f x) := (w m).trans (l x m)
  refine ⟨_,arg ∘ g,r,Set.disjoint_left.mpr ?_,?_,?_⟩
  · intro x m t
    have q : g x = 0 := t
    have z := vector_unit (f x)
    rw [← e _ m,q] at z
    norm_num [SumBall.norm] at z
  · intro x m
    exact ((arg_cont (u := g x) m).comp c.continuousAt).continuousWithinAt
  intro x m
  rw [Function.comp_apply,e x m,arg_vector]

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
