import ArborescentTopology.ReadRuns

/-!
# Reading the closure in the changed axis as a torus curve
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Pin

theorem bridge_moving : Moving bridge := by
  rintro (_|_|_) <;> simp only [bridge,Roof.pass] <;> fun_prop

theorem bridge_over : Priority place bridge := by
  intro t i j n e
  have a := t.prop.1
  have b := t.prop.2
  have s : t.val-1/2 = 0 := by
    cases i <;> cases j <;> simp only [bridge,Roof.pass,sign,Bool.false_eq_true,ite_true,ite_false] at e <;> grind
  cases i <;> cases j <;> try exact (n rfl).elim
  all_goals norm_num [bridge,Roof.pass,sign,s] at e
  all_goals norm_num [bridge,Roof.pass,sign,s,place,Ordered]

theorem bridge_read : openClass (openBraid bridge) = letter false := by
  have h := bridge_start.trans (cross_start false).symm
  have k := bridge_end.trans (cross_end false).symm
  have a : Guided bridge (crossAt false) := by
    refine guided place_inj bridge_moving (cross_moving _) bridge_over (cross_priority _) ?_ ?_
    · rw [bridge_start,cross_start]
      exact SameOrder.refl rest_inj
    rw [bridge_end,cross_end]
    exact SameOrder.refl (rest_inj.comp (swap false).injective)
  exact open_iff.mpr (a.fixed h k (by intro i;rw [bridge_start];rfl)
    (by intro i;rw [bridge_end];rfl)).strands

theorem section_read (i) :
    openClass (openBraid (sectionPath i)) = Wing.countWord i (letter true) * letter false := by
  rw [sectionPath,stack_open (section_match i),reorder_open,class_join,bridge_read,run_read]

theorem closure_read : linkClass (closedBraid fullPath) = oddWord true := by
  rw [fullPath,stack_closed full_match,reorder_open,class_close,section_read,section_read]
  rfl

theorem original_torus : Pairs original (Direct.torusCurve 3 5) :=
  swept_pair.trans (word_pair closure_read)

end Jones.Arborescent.Pillow.Geometry.Weave
