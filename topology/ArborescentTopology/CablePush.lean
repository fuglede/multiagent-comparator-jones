import ArborescentTopology.CableDirection

/-!
# An injective displacement of the normal plane fixing a half plane
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

abbrev Normal := Angle × Plane

def core (z : Angle) : Normal := (z,0)

def punctured : Set Normal := (range core)ᶜ

theorem punctured_iff (z : Normal) : z ∈ punctured ↔ z.2 ≠ 0 := by
  rcases z with ⟨z,u⟩
  simp [punctured,core,eq_comm]

def bend (r x : ℝ) := max r x / (1+max 0 (r-x))

theorem bend_denom (r x : ℝ) : 0 < 1+max 0 (r-x) :=
  add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)

theorem bend_cont (r) : Continuous (bend r) := by
  unfold bend
  have a : Continuous (fun x : ℝ => max r x) := by fun_prop
  have b : Continuous (fun x : ℝ => 1+max 0 (r-x)) := by fun_prop
  exact a.div b (fun _ => (bend_denom _ _).ne')

theorem bend_fixed (p : r ≤ s) : bend r s = s := by
  simp [bend,max_eq_right p,max_eq_left (sub_nonpos.mpr p)]

theorem bend_pos (h : 0 < r) (s) : 0 < bend r s :=
  div_pos (lt_of_lt_of_le h (le_max_left _ _)) (bend_denom _ _)

theorem bend_strict (h : 0 < r) : StrictMono (bend r) := by
  intro x y g
  rcases le_or_gt r x with p|p
  · rwa [bend_fixed p,bend_fixed (p.trans g.le)]
  rcases le_or_gt y r with l|l
  · unfold bend
    rw [max_eq_left p.le,max_eq_left l]
    refine div_lt_div_of_pos_left h (bend_denom r y) ?_
    rw [max_eq_right (sub_nonneg.mpr l),max_eq_right (sub_nonneg.mpr p.le)]
    linarith
  rw [bend_fixed l.le,bend,max_eq_left p.le]
  exact lt_trans (div_lt_self h (by linarith [le_max_right (0:ℝ) (r-x)])) l

def push (r : ℝ) (z : Normal) : Normal := (z.1,bend r z.2.1,z.2.2)

theorem push_cont (r) : Continuous (push r) :=
  continuous_fst.prodMk (((bend_cont r).comp continuous_snd.fst).prodMk continuous_snd.snd)

theorem push_inj (h : 0 < r) : Function.Injective (push r) := by
  rintro ⟨a,x,y⟩ ⟨b,u,v⟩ e
  simp only [push,Prod.mk.injEq] at e ⊢
  exact ⟨e.1,(bend_strict h).injective e.2.1,e.2.2⟩

theorem push_off (h : 0 < r) (z) : push r z ∈ punctured :=
  (punctured_iff _).mpr fun e => (bend_pos h _).ne' (congrArg Prod.fst e)

theorem push_fixed {z : Normal} (h : r ≤ z.2.1) : push r z = z := by
  simp [push,bend_fixed h]

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
