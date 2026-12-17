import ArborescentTopology.StackedPairs

/-!
# The two elementary positive interchanges
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

inductive Pin
  | low | centerPin | high
  deriving DecidableEq

open Pin

instance : Fintype Pin where
  elems := {low,centerPin,high}
  complete i := by cases i <;> simp

def place : Pin → ℝ
  | low => -1
  | centerPin => 0
  | high => 1

theorem place_inj : Function.Injective place := by
  rintro (_|_|_) (_|_|_) <;> norm_num [place]

def rest (i : Pin) : Plane := (place i,0)

def swap (b : Bool) := if b then Equiv.swap centerPin high else Equiv.swap low centerPin

def crossAt (b : Bool) (t : I) (i : Pin) : Plane :=
  (mix t (place i) (place (swap b i)),bumpWeight place t i)

theorem cross_start (b : Bool) : crossAt b 0 = rest := by
  funext i
  simp [crossAt,bumpWeight,rest,mix]

theorem cross_end (b : Bool) : crossAt b 1 = rest ∘ swap b := by
  funext i
  simp [crossAt,bumpWeight,rest,mix]

theorem cross_moving (b : Bool) : Moving (crossAt b) := by
  intro i
  unfold crossAt mix bumpWeight
  fun_prop

theorem cross_change (b : Bool) (t : I) (i j : Pin) (n : i ≠ j)
    (e : (crossAt b t i).1 = (crossAt b t j).1) :
    swap b i = j ∧ 0 < (t:ℝ)*(1-(t:ℝ)) := by
  have v := interior_time (t := t)
    (fun p => by rw [p,cross_start] at e;exact n (place_inj e))
    (fun p => by rw [p,cross_end] at e;exact n ((swap b).injective (place_inj e)))
  refine ⟨?_,v⟩
  by_contra q
  exact Ordered.ne (x := place i) (y := place j) (z := place (swap b i)) (w := place (swap b j))
    (by cases b <;> cases i <;> cases j <;> norm_num [swap,place,Ordered,Equiv.swap_apply_of_ne_of_ne] at *) t e

def Aligned (b : Bool) (e : Equiv.Perm Pin) := ∀ i j, i ≠ j → swap b (e i) = e j →
  Ordered (place (e i)) (place (e j)) (place i) (place j)

theorem swap_priority {b : Bool} {e : Equiv.Perm Pin} (u : Aligned b e) :
    Priority place (reorder e (crossAt b)) := by
  intro t i j v h
  obtain ⟨s,w⟩ := cross_change b t _ _ (e.injective.ne v) h
  exact (u _ _ v s).imp (fun ⟨a,c⟩ => ⟨mul_lt_mul_of_pos_left a w,c⟩)
    (fun ⟨a,c⟩ => ⟨mul_lt_mul_of_pos_left a w,c⟩)

theorem cross_priority (b : Bool) : Priority place (crossAt b) :=
  swap_priority (e := 1) (b := b) fun _ _ n _ => .self (place_inj.ne n)

theorem rest_inj : Function.Injective (fun i => (rest i).1) := place_inj

def generator (b : Bool) := openBraid (crossAt b)

end Jones.Arborescent.Pillow.Geometry.Weave
