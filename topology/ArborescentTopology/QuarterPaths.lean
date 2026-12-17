import ArborescentTopology.RoofMatch

/-!
# The four successive intervals of the braid about the new axis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Pin

def run (i : Bool) (t : I) : Pin → Plane
  | low => (-1,0)
  | centerPin => Wing.pass i ((t:ℝ)-1/2) false
  | high => Wing.pass i ((t:ℝ)-1/2) true

def bridge (t : I) : Pin → Plane
  | low => Roof.pass ((t:ℝ)-1/2) false
  | centerPin => Roof.pass ((t:ℝ)-1/2) true
  | high => (1,0)

theorem run_start (i) : run i 0 = rest := by
  funext k
  cases k <;> norm_num [run,rest,place,Wing.pass,sign,
    Wing.offset_outer i (by norm_num : (1:ℝ)/2 ≤ |-(1/2)|),
    Wing.height_outer i (by norm_num : (1:ℝ)/2 ≤ |-(1/2)|)]

theorem run_end (i) : run i 1 = rest ∘ swap true := by
  funext k
  cases k <;> norm_num [run,rest,place,swap,Equiv.swap_apply_of_ne_of_ne,Wing.pass,sign,
    Wing.offset_outer i (by norm_num : (1:ℝ)/2 ≤ |1/2|),
    Wing.height_outer i (by norm_num : (1:ℝ)/2 ≤ |1/2|)]

theorem bridge_start : bridge 0 = rest := by
  funext k
  cases k <;> norm_num [bridge,rest,place,Roof.pass,sign]

theorem bridge_end : bridge 1 = rest ∘ swap false := by
  funext k
  cases k <;> norm_num [bridge,rest,place,Roof.pass,sign,swap,Equiv.swap_apply_of_ne_of_ne]

def sectionPath (i : Bool) := stack (run i) (reorder (swap true) bridge)
def fullPath := stack (sectionPath false) (reorder (shift true) (sectionPath true))

theorem section_match (i) : run i 1 = reorder (swap true) bridge 0 := by
  rw [run_end,reorder,bridge_start]

theorem section_start (i) : sectionPath i 0 = rest := (stack_zero (section_match i)).trans (run_start i)

theorem section_end (i) : sectionPath i 1 = rest ∘ shift true := by
  rw [sectionPath,stack_one (section_match i),reorder,bridge_end]
  rfl

theorem full_match : sectionPath false 1 = reorder (shift true) (sectionPath true) 0 := by
  rw [section_end,reorder,section_start]

theorem full_corner (i j : Bool) (t : I) :
    Set.range (fullPath (corner i j t)) = Set.range (if j then bridge t else run i t) := by
  have v {N : Type} (f : I → N → Plane) (e : Equiv.Perm N) (s) :
      Set.range (reorder e f s) = Set.range (f s) := by
    ext p
    exact (e.surjective.exists (p := fun i => f s i = p)).symm
  rw [fullPath,corner,stack_scale full_match]
  cases i <;> cases j <;> simp only [ite_true,ite_false,Bool.false_eq_true,v,sectionPath,
    stack_scale (section_match _)]

end Jones.Arborescent.Pillow.Geometry.Weave
