import ArborescentTopology.RibbonCut

/-!
# Naming the two sides of each doubled strand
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

abbrev Names (ι κ : Type) := (κ ⊕ ι × Bool) × Bool

def outer (p : κ × Bool) : Names ι κ := (inl p.1,p.2)

def strand (k : κ) (s : Bool) : Names ι κ := outer (k,s)

def inner (i : ι) (j b : Bool) : Names ι κ := (inr (i,j),b)

def crossing (s : Bool) (i : ι) (a b c d : κ) : List (Gate (Names ι κ)) :=
  [.oriented s false true (strand a false) (strand b true) (inner i false false) (inner i true true),
   .oriented s true true (strand a true) (inner i true true) (inner i false true) (strand d true),
   .oriented s false false (inner i false false) (strand b false) (strand c false) (inner i true false),
   .oriented s true false (inner i false true) (inner i true false) (strand c true) (strand d false)]

def parallelColors (κ α : Type) : (κ × Bool → α) ≃ (κ → Pair α) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd _)

def colors (ι κ α : Type) :
    (Names ι κ → α) ≃ ((κ → Pair α) × (ι → Pair (Pair α))) :=
  ((parallelColors _ _).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    ((Equiv.refl _).prodCongr (parallelColors _ _))

def paint (f : κ → Pair α) (g : ι → Pair (Pair α)) := (colors ι κ α).symm (f,g)

theorem paint_outer (f : κ → Pair α) (g : ι → Pair (Pair α)) :
    paint f g ∘ outer = (parallelColors _ _).symm f := by
  funext p
  rcases p with ⟨k,_|_⟩ <;> rfl

def square (x : ℝ) (s : Bool) (a b c d : Pair α) (m : Pair (Pair α)) : ℝ :=
  (directed x s false true a.1 b.2 m.1.1 m.2.2 * directed x s true true a.2 m.2.2 m.1.2 d.2) *
  (directed x s false false m.1.1 b.1 c.1 m.2.1 * directed x s true false m.1.2 m.2.1 c.2 d.1)

theorem weight_crossing (x : ℝ) (s : Bool) (i : ι) (a b c d : κ)
    (f : κ → Pair α) (g : ι → Pair (Pair α)) :
    weightList x (paint f g) (crossing s i a b c d) =
      square x s (f a) (f b) (f c) (f d) (g i) := by
  simp only [crossing,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Gate.oriented_cost,square,mul_assoc]
  rfl

theorem square_sum [Fintype α] (x : ℝ) (s : Bool) (a b c d : Pair α) :
    ∑ m, square x s a b c d m = doubled x s a b c d := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type,row,row,Finset.sum_mul_sum,Finset.sum_comm]
  rfl

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
