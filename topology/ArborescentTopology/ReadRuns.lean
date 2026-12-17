import ArborescentTopology.ReadWings

/-!
# The returning strand and the runs on the two active pins
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Pin

def shiftPair (j : Bool) : Equiv.Perm Pin := if j then 1 else swap true

def seats (j : Bool) := rest ∘ shiftPair j

theorem seats_start : seats true = rest := rfl
theorem seats_end : seats false = rest ∘ swap true := rfl

theorem seats_cross (j) : reorder (shiftPair j) (crossAt true) 1 = seats (!j) := by
  rw [reorder,cross_end]
  funext k
  cases j <;> cases k <;> norm_num [shiftPair,seats,swap,Equiv.swap_apply_of_ne_of_ne]

theorem run_moving (i) : Moving (run i) := by
  have v := Wing.offset_cont i
  have w := Wing.height_cont i
  rintro (_|_|_) <;> simp only [run,Wing.pass] <;> fun_prop

theorem run_low (i t j) : -1 < (Wing.pair i t j).1 := by
  have k := abs_le.mpr (center_value t)
  have v := abs_le.mp (Wing.offset_bound i k)
  cases j <;> simp only [Wing.pair,Wing.pass,sign,ite_false,ite_true,Bool.false_eq_true] <;>
    linarith [v.1,v.2]

theorem run_order {i t j} (h : (Wing.pair i t (!j)).1 < (Wing.pair i t j).1) :
    SameOrder (run i t) (seats j) := by
  have l := run_low i t false
  have r := run_low i t true
  rintro (_|_|_) (_|_|_) n <;> try exact (n rfl).elim
  all_goals
    cases j <;> norm_num [seats,shiftPair,Ordered,swap,Equiv.swap_apply_of_ne_of_ne,rest,place] <;>
      first | exact h | exact l | exact r

theorem run_height {i t j}
    (h : (Wing.pair i t false).1 = (Wing.pair i t true).1 →
      (Wing.pair i t (!j)).2 < (Wing.pair i t j).2) :
    ∀ x y, x ≠ y → (run i t x).1 = (run i t y).1 →
      Ordered (run i t x).2 (run i t y).2 (place (shiftPair j x)) (place (shiftPair j y)) := by
  have l := run_low i t false
  have r := run_low i t true
  rintro (_|_|_) (_|_|_) n e <;>
    try first | exact (n rfl).elim | exact (l.ne e).elim | exact (r.ne e).elim | exact (l.ne' e).elim | exact (r.ne' e).elim
  all_goals
    specialize h (by first | exact e | exact e.symm)
    cases j <;> norm_num [shiftPair,Ordered,swap,Equiv.swap_apply_of_ne_of_ne,place] <;> exact h

theorem run_span {i a b j} (k : Swing (Wing.pair i) a b j j) :
    Span (run i) a b (seats j) (seats (!j)) (letter true) := by
  have p : Priority (place ∘ shiftPair j) (reorder (shiftPair j) (crossAt true)) :=
    fun t _ _ n => cross_priority true t _ _ ((shiftPair j).injective.ne n)
  have l : reorder (shiftPair j) (crossAt true) 0 = seats j := by rw [reorder,cross_start];rfl
  have e : openClass (openBraid (reorder (shiftPair j) (crossAt true))) = letter true := by
    rw [reorder_open];rfl
  rw [← l,← seats_cross,← e]
  apply single_span (g := reorder (shiftPair j) (crossAt true)) k.lower k.strict k.upper (run_moving i)
    (fun z => cross_moving true (shiftPair j z)) (place_inj.comp (shiftPair j).injective) p
  · intro t h
    rw [l]
    exact run_order (k.left t h)
  · intro t h
    rw [seats_cross]
    exact run_order (by rw [Bool.not_not];exact k.right t h)
  exact fun t u v => run_height (k.mid t u v)

theorem run_read (i) : openClass (openBraid (run i)) = Wing.countWord i (letter true) := by
  have k := (Wing.pair_table i).read (p := seats) (g := run i) (A := letter true)
    (by norm_num) (by norm_num) (by norm_num) run_span
  exact Span.full (by rw [run_start,run_end];exact k)
    (by intro j;rw [run_start];rfl) (by intro j;rw [run_end];rfl)

end Jones.Arborescent.Pillow.Geometry.Weave
