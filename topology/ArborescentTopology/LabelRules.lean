import ArborescentTopology.ProjectionSpan

/-!
# Matching binary labelings across a shared subset
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type}
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

/-- A condition on binary labels, with its precise domain. -/
structure Rule (X : Type) where
  dom : Set X
  allows : (X → Bool) → Prop
  congr : ∀ {f g}, allows f → EqOn f g dom → allows g

namespace Rule

variable {P Q R U : Rule X}

def plain [TopologicalSpace X] (A : Set X) : Rule X where
  dom := A
  allows f := ContinuousOn f A
  congr a h := a.congr h.symm

def joint (P Q : Rule X) : Rule X where
  dom := P.dom ∪ Q.dom
  allows f := P.allows f ∧ Q.allows f
  congr a h := ⟨P.congr a.1 (h.mono subset_union_left),Q.congr a.2 (h.mono subset_union_right)⟩

def push (P : Rule X) (j : X → Y) : Rule Y where
  dom := j '' P.dom
  allows f := P.allows (f ∘ j)
  congr a h := P.congr a (fun _ hx => h (mem_image_of_mem j hx))

/-- The extension from shared observations is unique on the target. -/
structure Extends (P Q : Rule X) (S : Set X) : Prop where
  extend : ∀ f, P.allows f → ∃ g, Q.allows g ∧ EqOn g f S
  uniq : ∀ {f g}, Q.allows f → Q.allows g → EqOn f g S → EqOn f g Q.dom

structure Same (P Q : Rule X) (S : Set X) : Prop where
  left : S ⊆ P.dom
  right : S ⊆ Q.dom
  toRight : Extends P Q S
  toLeft : Extends Q P S

theorem Same.refl (P : Rule X) : Same P P P.dom :=
  ⟨subset_rfl,subset_rfl,⟨fun f a => ⟨f,a,fun _ _ => rfl⟩,fun _ _ e => e⟩,
     ⟨fun f a => ⟨f,a,fun _ _ => rfl⟩,fun _ _ e => e⟩⟩

theorem Extends.push (a : Extends P Q S) {j : X → Y} (b : Function.Injective j) :
    Extends (P.push j) (Q.push j) (j '' S) := by
  constructor
  · intro l k
    obtain ⟨u,h,e⟩ := a.extend (l ∘ j) k
    refine ⟨Function.extend j u l,?_,?_⟩
    · change Q.allows (_ ∘ j)
      rwa [show Function.extend j u l ∘ j = u from funext (b.extend_apply u l)]
    rintro _ ⟨x,hx,rfl⟩
    rw [b.extend_apply]
    exact e hx
  intro l m u v w
  rintro _ ⟨x,hx,rfl⟩
  exact a.uniq (f := l ∘ j) (g := m ∘ j) u v (fun _ z => w (mem_image_of_mem j z)) hx

theorem Same.push (a : Same P Q S) {j : X → Y} (b : Function.Injective j) :
    Same (P.push j) (Q.push j) (j '' S) :=
  ⟨image_mono a.left,image_mono a.right,a.toRight.push b,a.toLeft.push b⟩

theorem paste (e : EqOn f g (A ∩ B)) : ∃ h, EqOn h f A ∧ EqOn h g B := by
  refine ⟨fun x => if x ∈ A then f x else g x,fun _ hx => ite_eq_left hx,?_⟩
  exact fun _ hx => ite_eq_right_iff.mpr fun k => e ⟨k,hx⟩

theorem Extends.joint (a : Extends P Q S) (b : Extends R U T)
    (u : S ⊆ Q.dom) (v : T ⊆ U.dom) (m : Q.dom ∩ U.dom ⊆ S ∩ T) :
    Extends (P.joint R) (Q.joint U) (S ∪ T) := by
  constructor
  · intro l k
    obtain ⟨x,h,e⟩ := a.extend l k.1
    obtain ⟨y,r,d⟩ := b.extend l k.2
    obtain ⟨z,p,q⟩ := paste (A := Q.dom) (B := U.dom)
      (fun _ w => (e (m w).1).trans (d (m w).2).symm)
    exact ⟨z,⟨Q.congr h p.symm,U.congr r q.symm⟩,
      (p.mono u |>.trans e).union (q.mono v |>.trans d)⟩
  intro l k c d e
  exact (a.uniq c.1 d.1 (e.mono subset_union_left)).union
    (b.uniq c.2 d.2 (e.mono subset_union_right))

theorem Same.joint (a : Same P Q S) (b : Same R U T)
    (m : P.dom ∩ R.dom ⊆ S ∩ T) (n : Q.dom ∩ U.dom ⊆ S ∩ T) :
    Same (P.joint R) (Q.joint U) (S ∪ T) :=
  ⟨union_subset_union a.left b.left,union_subset_union a.right b.right,
    a.toRight.joint b.toRight a.right b.right n,a.toLeft.joint b.toLeft a.left b.left m⟩

end Rule

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
