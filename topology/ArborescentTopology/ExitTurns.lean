import ArborescentTopology.ExitLog

/-!
# Comparing the angular separations of two visible points
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {F G : Angle → Plane} {l : Pairs → ℝ}

def arc (F : Angle → Plane) (u v : Angle) := bearing (arg (F u)) (F v - F u)

theorem Clear.arc_cont (a : Clear F u) (c : Continuous F) (i : Function.Injective F) :
    Continuous (fun v : Others u => arc F u v.val) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  exact (bearing_cont (sub_ne_zero.mpr (i.ne v.prop.symm)) (a.2 _ v.prop)).comp
    (f:=fun v : Others u => F v.val - F u)
    ((c.comp continuous_subtype_val).sub continuous_const).continuousAt

theorem Clear.arc_swap (a : Clear F u) (b : Clear F v) (i : Function.Injective F)
    (k : u ≠ v) : arc F u v - arc F v u =
      CircuitOrder.dist (arg (F u)) (arg (F v)) - 1 := by
  have t := chord (a.distinct b i k) (norm_pos a.1) (norm_pos b.1)
  rwa [recover a.1,recover b.1] at t

def defect (F G : Angle → Plane) (l : Pairs → ℝ) (p : Pairs) :=
  arc F p.val.1 p.val.2 - arc G p.val.1 p.val.2 - l p

def across (u : Angle) : Pairs :=
  ⟨(u,u+phase 1),fun h => Sense.half_ne_zero (add_eq_left.mp h.symm)⟩

def spin (F G : Angle → Plane) (l : Pairs → ℝ) (u : Angle) := defect F G l (across u)

theorem defect_phase (d : ∀ p, phase (l p) = correction F G p) (p : Pairs) :
    phase (defect F G l p) = arg (G p.val.1) - arg (F p.val.1) := by
  change phase (bearing _ _) - phase (bearing _ _) - phase (l p) = _
  rw [bearing_phase,bearing_phase,d,correction]
  unfold difference
  abel

theorem fixed_spin (i : Function.Injective F) (j : Function.Injective G)
    (c : Continuous F) (t : Continuous G) (w : Continuous l)
    (d : ∀ p, phase (l p) = correction F G p) (a : Clear F u) (b : Clear G u)
    (k : u ≠ v) : defect F G l ⟨(u,v),k⟩ = spin F G l u := by
  have := others_connected u
  let f (z : Others u) : Pairs := ⟨(u,z.val),z.prop⟩
  have g : Continuous f := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have h : Continuous (fun z => defect F G l (f z)) :=
    ((a.arc_cont c i).sub (b.arc_cont t j)).sub (w.comp g)
  exact real_unique h (u:=arg (G u)-arg (F u)) (fun z => defect_phase d (f z))
    ⟨v,k⟩ ⟨_,(across u).prop⟩

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
