import ArborescentTopology.OddSwings

/-!
# The original three and five crossings as products of crossing tiles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

theorem ends (i) : track i 0 = pins true ∧ track i 1 = pins false := by
  have l (j t) (h : position i j t = -1) : index i j t = -1 :=
    (clock_order i).injOn (index_mem i j t) (by norm_num [Domain])
      ((index_eq i j t).trans (h.trans (clock_ends i).1.symm))
  have r (j t) (h : position i j t = 1) : index i j t = 1/2 :=
    (clock_order i).injOn (index_mem i j t) (by norm_num [Domain])
      ((index_eq i j t).trans (h.trans (clock_ends i).2.symm))
  have a : ∀ j t, |position i j t| = 1 → track i t j = (-sign i * position i j t,0) := by
    intro j t h
    rcases eq_or_eq_neg_of_abs_eq (b := (1:ℝ)) (h.trans (abs_one).symm) with v|v
    · norm_num [track,r j t v,v,denom,offset_outer i (by norm_num : (1:ℝ)/2 ≤ |1/2|),
        height_outer i (by norm_num : (1:ℝ)/2 ≤ |1/2|)]
      ring
    norm_num [track,l j t v,v,denom,offset_outer i (by norm_num : (1:ℝ)/2 ≤ |-1|),
      height_outer i (by norm_num : (1:ℝ)/2 ≤ |-1|)]
  constructor <;> funext j <;> rw [a] <;> cases i <;> cases j <;> norm_num [pins,position,sign]

theorem read (i) : openClass (openBraid (track i)) = countWord i (openClass (crossing false)) := by
  have k := (track_table i).read (p := pins) (A := openClass (crossing false))
    (g := track i) (by norm_num) (by norm_num) (by norm_num) (fun s => s.two false (moving i))
  exact Span.full (by rw [(ends i).1,(ends i).2];exact k)
    (by intro j;rw [(ends i).1];rfl) (by intro j;rw [(ends i).2];rfl)

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
