import ArborescentTopology.AngleUnits
import ArborescentTopology.PortCylinder

/-!
# The two winding rows of an arbitrary continuous map of a torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

structure Degree (f : Torus → Torus) (A : M) : Prop where
  first : SameClass (Prod.fst ∘ f) (Graph.form A.a A.b)
  second : SameClass (Prod.snd ∘ f) (Graph.form A.c A.d)

theorem matrix (h : Continuous f) : ∃ A, Degree f A := by
  obtain ⟨a,b,c⟩ := angle_class h.fst
  obtain ⟨i,j,k⟩ := angle_class h.snd
  exact ⟨⟨a,b,i,j⟩,c,k⟩

theorem form_unique {a b c d : ℤ}
    (h : SameClass (Graph.form a b) (Graph.form c d)) : a = c ∧ b = d := by
  have v := h.pre (show Continuous (fun x : Angle => (x,(0:Angle))) by fun_prop)
  have w := h.pre (show Continuous (fun x : Angle => ((0:Angle),x)) by fun_prop)
  simp only [Function.comp_def,Graph.form,smul_zero,add_zero,zero_add] at v w
  exact ⟨unique_degree v,unique_degree w⟩

theorem Degree.unique (h : Degree f A) (k : Degree f B) : A = B := by
  obtain ⟨a,b⟩ := form_unique (h.first.symm.trans k.first)
  obtain ⟨c,d⟩ := form_unique (h.second.symm.trans k.second)
  cases A
  cases B
  exact M.mk.injEq .. |>.mpr ⟨a,b,c,d⟩

theorem Degree.row (h : Degree f A) (a b : ℤ) :
    SameClass (Graph.form a b ∘ f)
      (Graph.form (a*A.a+b*A.c) (a*A.b+b*A.d)) := by
  have t := (h.first.smul a).add (h.second.smul b)
  have e : a • Graph.form A.a A.b + b • Graph.form A.c A.d =
      Graph.form (a*A.a+b*A.c) (a*A.b+b*A.d) := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,Graph.form,add_smul,mul_smul,smul_add]
    abel
  rw [e] at t
  exact t

theorem Degree.comp (h : Degree f A) (k : Degree g B) (c : Continuous g) :
    Degree (f ∘ g) (A.mul B) :=
  ⟨(h.first.pre c).trans (k.row _ _),(h.second.pre c).trans (k.row _ _)⟩

theorem identity : Degree id M.one := by
  constructor
  · rw [show Graph.form M.one.a M.one.b = Prod.fst by funext x;simp [Graph.form,M.one]]
    exact SameClass.refl _
  rw [show Graph.form M.one.c M.one.d = Prod.snd by funext x;simp [Graph.form,M.one]]
  exact SameClass.refl _

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
