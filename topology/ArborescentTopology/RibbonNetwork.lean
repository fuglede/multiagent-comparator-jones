import ArborescentTopology.RibbonNames

/-!
# The state sum of a cable with arbitrary exterior wiring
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

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
theorem blocks_weight (x : ℝ) (g : κ → α) (F : ι → List (Gate κ)) (L : List ι) :
    weightList x g (L.flatMap F) = (L.map (fun i => weightList x g (F i))).prod := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_cons,List.prod_cons,← ih]
    simp only [weightList,List.map_append,List.prod_append]

def bundle (s : ι → Bool) (p q : ι × Bool → κ) :=
  (entries ι).flatMap fun i => crossing (s i) i (p (i,false)) (p (i,true)) (q (i,false)) (q (i,true))

omit [Fintype κ] in
theorem bundle_weight (x : ℝ) (s : ι → Bool) (p q : ι × Bool → κ)
    (f : κ → Pair α) (g : ι → Pair (Pair α)) :
    weightList x (paint f g) (bundle s p q) =
      ∏ i, square x (s i) (f (p (i,false))) (f (p (i,true)))
        (f (q (i,false))) (f (q (i,true))) (g i) := by
  rw [bundle,blocks_weight,entries,List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ => weight_crossing ..

def withEnds (s : ι → Bool) (p q : ι × Bool → κ) (E : List (Gate (κ × Bool))) :=
  network (Names ι κ) (E.map (Gate.map outer) ++ bundle s p q)

omit [Fintype κ] in
theorem weight_ends (x : ℝ) (s : ι → Bool) (p q : ι × Bool → κ) (E : List (Gate (κ × Bool)))
    (f : κ → Pair α) (g : ι → Pair (Pair α)) :
    weightList x (paint f g) (E.map (Gate.map outer) ++ bundle s p q) =
      weightList x ((parallelColors κ α).symm f) E * weightList x (paint f g) (bundle s p q) := by
  rw [← paint_outer f g,← map_weight]
  simp only [weightList,List.map_append,List.prod_append]

theorem total_ends [Fintype α] [DecidableEq ι] [DecidableEq κ]
    (x : ℝ) (s : ι → Bool) (p q : ι × Bool → κ) (E : List (Gate (κ × Bool))) :
    total x α (withEnds s p q E) = ∑ f : κ → Pair α,
      weightList x ((parallelColors κ α).symm f) E *
        ∏ i, doubled x (s i) (f (p (i,false))) (f (p (i,true))) (f (q (i,false))) (f (q (i,true))) := by
  rw [withEnds,total_network]
  have t : (fun a b : Names ι κ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Names ι κ)) := Subsingleton.elim _ _
  rw [t,← Equiv.sum_comp (colors ι κ α).symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp_rw [← square_sum]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (weight_ends x s p q E f g).trans (congrArg (_ * ·) (bundle_weight x s p q f g))

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
