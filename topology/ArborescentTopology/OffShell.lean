import ArborescentTopology.OffRules

/-!
# Cutting a tangle ball at the sphere containing the pushed-in arcs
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

open Patch

attribute [local irreducible] Ball.pt


abbrev Core := ↥(Ball.inner half)

def skin (p : Boundary) : Core := ⟨pt half p,by
  change level _ ≤ half
  rw [level_pt]⟩

def shell (x : I × Boundary) := pt (SumBall.scale true x.1) x.2

theorem skin_cont : Continuous skin :=
  (pt_continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

theorem skin_inj : Function.Injective skin := by
  intro p q e
  exact (pt_eq.mp (congrArg Subtype.val e)).2.resolve_left
    (by norm_num [half,Subtype.ext_iff])

theorem outer_level (r : I) : half ≤ SumBall.scale true r := by
  change (1:ℝ)/2 ≤ (1+r.val)/2
  linarith [r.prop.1]

theorem outside_joint :
    Joint skin (fun p => ((0:I),p)) Subtype.val shell := by
  refine ⟨.subtypeVal,?_,?_⟩
  · have c : Continuous shell :=
      pt_continuous.comp (((scale_continuous true).comp continuous_fst).prodMk continuous_snd)
    apply IsClosedEmbedding.isEmbedding
    apply c.isClosedEmbedding
    rintro ⟨s,x⟩ ⟨t,y⟩ e
    obtain ⟨r,h⟩ := pt_eq.mp e
    have d : SumBall.scale true s ≠ 0 := by
      intro q
      have l := outer_level s
      rw [q] at l
      change (1:ℝ)/2 ≤ 0 at l
      norm_num at l
    exact Prod.ext (scale_inj true r) (h.resolve_left d)
  rintro ⟨x,a⟩ ⟨r,p⟩
  change level x ≤ half at a
  change x = pt (SumBall.scale true r) p ↔ _
  constructor
  · rintro rfl
    rw [level_pt] at a
    have e := le_antisymm a (outer_level r)
    have t : r = 0 := scale_inj true (e.trans (by ext;norm_num [SumBall.scale,bit,half]))
    exact ⟨p,Subtype.ext (congrArg (fun z => pt z p) e),Prod.ext t rfl⟩
  rintro ⟨q,b,u⟩
  rw [show r = 0 from congrArg Prod.fst u,show p = q from congrArg Prod.snd u,
    show SumBall.scale true 0 = half by ext;norm_num [SumBall.scale,bit,half]]
  exact congrArg Subtype.val b

theorem outside_spans : Spans (Subtype.val : Core → Ball) shell := by
  intro x
  by_cases a : level x ≤ half
  · exact .inl ⟨⟨x,a⟩,rfl⟩
  obtain ⟨⟨t,p⟩,rfl⟩ := pt_onto x
  rw [level_pt] at a
  change ¬t.val ≤ 1/2 at a
  refine .inr ⟨(⟨2*t.val-1,by constructor <;> linarith [t.prop.2]⟩,p),?_⟩
  apply congrArg (fun r => pt r p)
  apply Subtype.ext
  change (1+(2*t.val-1))/2 = t.val
  ring

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
