import ArborescentTopology.CirclePath

/-!
# Decomposing a change of parameters on two disjoint circles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

def labelOf (e : Source ≃ₜ Source) (b : Bool) := (e (b,0)).1

theorem label_at (e : Source ≃ₜ Source) (x : Source) : labelOf e x.1 = (e x).1 :=
  isPreconnected_univ.constant (e.continuous.fst.comp (Continuous.prodMk_right x.1)).continuousOn
    (mem_univ (0 : Angle)) (mem_univ x.2)

theorem label_inverse (e : Source ≃ₜ Source) (b : Bool) :
    labelOf e.symm (labelOf e b) = b := by
  change labelOf e.symm (e (b,0)).1 = b
  rw [label_at,e.symm_apply_apply]

def exchange (e : Source ≃ₜ Source) : Equiv.Perm Bool where
  toFun := labelOf e
  invFun := labelOf e.symm
  left_inv := label_inverse e
  right_inv := label_inverse e.symm

theorem exchange_at (e : Source ≃ₜ Source) (x : Source) :
    exchange e x.1 = (e x).1 := label_at e x

theorem circle_inverse (e : Source ≃ₜ Source) (b : Bool) (z : Angle) :
    (e.symm (exchange e b,(e (b,z)).2)).2 = z := by
  rw [show exchange e b = (e (b,z)).1 from exchange_at e (b,z),Prod.mk.eta,e.symm_apply_apply]

def onCircle (e : Source ≃ₜ Source) (b : Bool) : Angle ≃ₜ Angle where
  toFun z := (e (b,z)).2
  invFun z := (e.symm (exchange e b,z)).2
  left_inv := circle_inverse e b
  right_inv z := by
    have t := circle_inverse e.symm (exchange e b) z
    rw [show exchange e.symm (exchange e b) = b from label_inverse e _] at t
    exact t
  continuous_toFun := e.continuous.snd.comp (Continuous.prodMk_right b)
  continuous_invFun := e.symm.continuous.snd.comp (Continuous.prodMk_right _)

def byCircle (π : Equiv.Perm Bool) (f : Bool → Angle → Angle) (x : Source) : Source :=
  (π x.1,f x.1 x.2)

theorem split_parameter (e : Source ≃ₜ Source) :
    byCircle (exchange e) (fun b => onCircle e b) = e :=
  funext fun x => Prod.ext (exchange_at e x) rfl

theorem byCircle_inj {f : Bool → Angle → Angle} (p : ∀ b, Function.Injective (f b)) :
    Function.Injective (byCircle π f) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ e
  have t : π b = π c := congrArg Prod.fst e
  obtain rfl := π.injective t
  exact Prod.ext rfl (p _ (congrArg Prod.snd e))

def relabel (π : Equiv.Perm Bool) (v : Bool → Bool) :=
  byCircle π (fun b => turnBack (v b))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
