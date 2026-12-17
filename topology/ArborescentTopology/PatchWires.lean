import ArborescentTopology.StripEnd

/-!
# Contracting a wire in a numbered patch
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

namespace Part

variable {P Q R T : Part ι}

theorem single_wire (b : ι) (A : PatchList ι 1) :
    Same (patch (.wire (inl b) (inr 0) :: A)) (plain (A.map (Gate.map (bind b)))) := by
  refine (plain_hide _).symm.trans ?_
  refine ((Same.join_plain [.wire (inl b) (inr (0:Fin 1))] A).symm.hide).trans ?_
  rw [← map_plain]
  exact bind_wire _ _

def splitOff (i : Fin (n+1)) : Fin (n+1) ≃ Fin n ⊕ Fin 1 :=
  (Equiv.swap i (Fin.last n)).trans finSumFinEquiv.symm

def peel (i : Fin (n+1)) : ι ⊕ Fin (n+1) → (ι ⊕ Fin n) ⊕ Fin 1 :=
  (Equiv.sumAssoc _ _ _).symm ∘ Sum.map id (splitOff i)

theorem peel_self (i : Fin (n+1)) :
    peel (ι:=ι) i (inr i) = inr 0 := by
  have t : splitOff i i = inr 0 := by
    rw [splitOff,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.symm_apply_eq]
    rfl
  simp only [peel,Function.comp_apply,Sum.map_inr,t]
  rfl

theorem peel_patch (A : PatchList ι (n+1)) (i : Fin (n+1)) :
    Same (patch A) (hide (patch (A.map (Gate.map (peel i))))) := by
  refine Same.rename (splitOff i) ?_
  simp only [patch,hide,map_comp]
  have t : (Equiv.sumAssoc ι (Fin n) (Fin 1)) ∘ peel i = Sum.map id (splitOff i) :=
    funext fun _ => Equiv.apply_symm_apply _ _
  rw [t]
  exact .refl _

def redirect (i : Fin (n+1)) (a : ι ⊕ Fin n) := bind a ∘ peel i

theorem erase_wire (i : Fin (n+1)) {u : ι ⊕ Fin (n+1)} (b : ι ⊕ Fin n)
    (w : peel i u = inl b) (A : PatchList ι (n+1)) :
    Same (patch (.wire u (inr i) :: A)) (patch (A.map (Gate.map (redirect i b)))) := by
  refine (peel_patch _ i).trans ?_
  rw [List.map_cons,Gate.map,w,peel_self]
  refine (single_wire _ _).hide.trans ?_
  rw [map_comp]
  exact plain_hide _

theorem patch_perm {A B : PatchList ι n} (w : A.Perm B) : Same (patch A) (patch B) :=
  (plain_hide _).symm.trans ((Same.perm w).hide.trans (plain_hide _))

theorem patch_flip (a b : ι ⊕ Fin n) (A : PatchList ι n) :
    Same (patch (.wire a b :: A)) (patch (.wire b a :: A)) := by
  refine (plain_hide _).symm.trans (Same.trans ?_ (plain_hide _))
  apply Same.hide
  exact (Same.join_plain [.wire a b] A).symm.trans
    (((wire_flip a b).join_left _).trans (Same.join_plain _ _))

theorem erase_opposite (i : Fin (n+1)) {u : ι ⊕ Fin (n+1)} (b : ι ⊕ Fin n)
    (w : peel i u = inl b) (A : PatchList ι (n+1)) :
    Same (patch (.wire (inr i) u :: A)) (patch (A.map (Gate.map (redirect i b)))) :=
  (patch_flip _ _ _).trans (erase_wire i b w A)

theorem empty_patch (A : PatchList ι 0) :
    Same (patch A) (plain (A.map (Gate.map (Sum.elim id Fin.elim0)))) := by
  refine Same.rename (Equiv.equivOfIsEmpty (Fin 0) Empty) ?_
  simp only [patch,plain,map_comp]
  apply List.Perm.of_eq
  congr 2
  funext y
  cases y with
  | inl => rfl
  | inr i => exact Fin.elim0 i

end Part

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
