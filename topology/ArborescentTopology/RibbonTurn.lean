import ArborescentTopology.RibbonEnds

/-!
# Half twists at the ends of an oppositely oriented band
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

def newEnds (p : Site ι) : Site (ι ⊕ Bool) :=
  ⟨inr false,inl p.b,inl p.u,inr true⟩

def turnGate (p : Site ι) (s r : Bool) : Gate (ι ⊕ Bool) :=
  if r then .crossing s (inr true) (inl p.a) (inl p.v) (inr false)
  else .crossing s (inl p.a) (inr true) (inr false) (inl p.v)

def addTurn (p : Site ι) (s r : Bool) (A : List (Gate ι)) :=
  turnGate p s r :: A.map (Gate.map inl)

theorem weight_turn (x : ℝ) (p : Site ι) (s r : Bool) (A : List (Gate ι)) (f : ι → α)
    (a b : α) :
    weightList x (Sum.elim f ((Equiv.boolArrowEquivProd α).symm (a,b)))
      ((newEnds p).along (addTurn p s r A)) =
    same a b * (same (f p.b) (f p.u) * (box x s (f p.a) b a (f p.v) * weightList x f A)) := by
  let g := Sum.elim f ((Equiv.boolArrowEquivProd α).symm (a,b))
  have e : weightList x g (A.map (Gate.map inl)) = weightList x f A := map_weight x inl g A
  unfold weightList at e
  have t : box x s b (f p.a) (f p.v) a = box x s (f p.a) b a (f p.v) := by
    rw [box_eq,box_eq,swap]
  cases r <;> simp only [Site.along,newEnds,addTurn,turnGate,weightList,List.map_cons,
    List.prod_cons,Bool.false_eq_true,ite_false,ite_true,Gate.cost]
  · rw [← e]
    rfl
  rw [← e,← t]
  rfl

theorem turn_sum [Fintype α] (h : Palette x α) (p : Site ι) (s r : Bool) (A : List (Gate ι))
    (f : ι → α) :
    ∑ u, weightList x (Sum.elim f u) ((newEnds p).along (addTurn p s r A)) =
      weightList x f (p.along A) := by
  rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd α).symm,Fintype.sum_prod_type]
  simp only [weight_turn,pinned,← Finset.mul_sum,← Finset.sum_mul,h.curl_top]
  rw [mul_left_comm]
  rfl

theorem turn_total [Fintype α] [Fintype ι] (h : Palette x α) (p : Site ι)
    (s r : Bool) (A : List (Gate ι)) :
    total x α (network _ ((newEnds p).along (addTurn p s r A))) =
      total x α (network _ (p.along A)) := by
  have b : (fun a c : ι ⊕ Bool => Classical.propDecidable (a = c)) =
      (inferInstance : DecidableEq (ι ⊕ Bool)) := Subsingleton.elim _ _
  rw [total_network,total_network,b,← Equiv.sum_comp
    (Equiv.sumArrowEquivProdArrow ι Bool α).symm,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun f _ => turn_sum h p s r A f

def OpenBand.turn (C : OpenBand) (s r : Bool) : OpenBand where
  names := C.names ⊕ Bool
  ends := newEnds C.ends
  rest := addTurn C.ends s r C.rest
  caps _ _ _ h := (turn_total h _ s r _).trans (C.caps _ _ h)

def OpenBand.twist (C : OpenBand) (l : List (Bool × Bool)) :=
  l.foldl (fun D i => D.turn i.1 i.2) C

theorem OpenBand.twisted (C : OpenBand) (l) (t : x ≠ 0) :
    let D := C.twist l
    x⁻¹^2*D.positive.value x - x^2*D.negative.value x = (x⁻¹-x)*delta x :=
  (C.twist l).skein t

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
