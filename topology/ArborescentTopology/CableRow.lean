import ArborescentTopology.CableParts

/-!
# A row of half twists with one distinguished closing crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

def twistBox (x : ℝ) (s : Bool) (a b : Bool → α) :=
  box x s (a false) (b true) (b false) (a true)

def entering (p : Site ι) (b : Bool) := if b then p.v else p.a

def leaving (p : Site ι) (b : Bool) := if b then p.b else p.u

def chain (x : ℝ) (t : Fin (m+1) → Bool) (a b : Bool → α) (g : Fin m → Bool → α) :=
  let v : Fin (m+1) → Bool → α := Fin.cons a g
  (∏ i, twistBox x (t (Fin.castSucc i)) (v i.castSucc) (g i)) *
    twistBox x (t (Fin.last m)) (v (Fin.last m)) b

theorem chain_first (x : ℝ) (t : Fin (m+2) → Bool) (a b c : Bool → α)
    (g : Fin m → Bool → α) :
    chain x t a b (Fin.cons c g) = twistBox x (t 0) a c * chain x (t ∘ Fin.succ) c b g := by
  dsimp only [chain,Function.comp_apply]
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,← Fin.succ_castSucc,Fin.cons_succ,
    ← Fin.succ_last,mul_assoc]

def OpenBand.row : (m : ℕ) → OpenBand → (Fin m → Bool) → OpenBand
  | 0,C,_ => C
  | m+1,C,t => row m (C.turn (t 0) false) (t ∘ Fin.succ)

def OpenBand.draw (C : OpenBand) (t : Fin (m+1) → Bool) :=
  closure (OpenBand.row m C (t ∘ Fin.castSucc)) (t (Fin.last m))

theorem closure_weight (C : OpenBand) (s : Bool) (x : ℝ) (f : C.names → α) :
    weightList x f ((if s then C.ends.over else C.ends.under) :: C.rest) =
      weightList x f C.rest * twistBox x s (f ∘ entering C.ends) (f ∘ leaving C.ends) := by
  rw [mul_comm]
  cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,Site.under,Site.over,
    weightList,List.map_cons,List.prod_cons,Gate.cost,twistBox,box_eq]
  · rw [swap]
    rfl
  rfl

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
