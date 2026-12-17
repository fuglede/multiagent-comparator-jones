import ArborescentTopology.ReadRoof

/-!
# The three and five crossings as order and height conditions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

def ahead (i : Bool) (a b q : ℝ) :=
  if i then q < -b ∨ -a < q ∧ q < 0 ∨ a < q ∧ q < b else q < -a ∨ 0 < q ∧ q < a

def upper (i : Bool) (a b q : ℝ) := if i then q = -b ∨ q = 0 ∨ q = b else q = -a ∨ q = a
def lower (i : Bool) (a q : ℝ) := if i then q = -a ∨ q = a else q = 0

structure Table (i : Bool) (a b q y z : ℝ) : Prop where
  pos : ahead i a b q → 0 < y
  neg : ahead i a b (-q) → y < 0
  over : upper i a b q → y = 0 ∧ 0 < z
  under : lower i a q → y = 0 ∧ z < 0

variable {i : Bool} {a b q y z y' z' : ℝ}

theorem Table.turn (h : Table i a b q y z) : Table i a b (-q) (-y) z := by
  refine ⟨fun k => neg_pos.mpr (h.neg k),fun k => neg_neg_of_pos (h.pos (neg_neg q ▸ k)),?_,?_⟩
  · intro l
    have d : upper i a b q := by cases i <;> simp only [upper,ite_true,ite_false,Bool.false_eq_true] at * <;> grind
    exact ⟨neg_eq_zero.mpr (h.over d).1,(h.over d).2⟩
  intro l
  have d : lower i a q := by cases i <;> simp only [lower,ite_true,ite_false,Bool.false_eq_true] at * <;> grind
  exact ⟨neg_eq_zero.mpr (h.under d).1,(h.under d).2⟩

theorem Table.add (h : Table i a b q y z) (k : Table i a b q y' z') :
    Table i a b q (y+y') (z+z') :=
  ⟨fun v => add_pos (h.pos v) (k.pos v),fun v => add_neg (h.neg v) (k.neg v),
   fun v => ⟨by rw [(h.over v).1,(k.over v).1,add_zero],add_pos (h.over v).2 (k.over v).2⟩,
   fun v => ⟨by rw [(h.under v).1,(k.under v).1,add_zero],add_neg (h.under v).2 (k.under v).2⟩⟩

theorem Table.div (h : Table i a b q y z) {r : ℝ} (k : 0 < r) : Table i a b q (y/r) (z/r) :=
  ⟨fun v => div_pos (h.pos v) k,fun v => div_neg_of_neg_of_pos (h.neg v) k,
    fun v => ⟨by rw [(h.over v).1,zero_div],div_pos (h.over v).2 k⟩,
    fun v => ⟨by rw [(h.under v).1,zero_div],div_neg_of_neg_of_pos (h.under v).2 k⟩⟩

theorem offset_pos (k : ahead i (1/10) (1/5) q) : 0 < offset i q := by
  cases i <;> simp only [ahead,offset,wave,min_def,max_def,ite_true,ite_false,Bool.false_eq_true] at * <;>
    grind

theorem base_table (i q) : Table i (1/10) (1/5) q (offset i q) (height i q) := by
  refine ⟨offset_pos,fun k => neg_pos.mp ((offset_neg i q) ▸ offset_pos k),?_,?_⟩
  · intro k
    cases i <;> simp only [upper,ite_true,ite_false,Bool.false_eq_true] at k
    · rcases k with rfl|rfl <;> norm_num [offset,wave,height]
    rcases k with rfl|rfl|rfl <;> norm_num [offset,wave,height]
  intro k
  cases i <;> simp only [lower,ite_true,ite_false,Bool.false_eq_true] at k
  · rw [k]
    norm_num [offset,wave,height]
  rcases k with rfl|rfl <;> norm_num [offset,wave,height]

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
