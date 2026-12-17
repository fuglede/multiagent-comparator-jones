import ArborescentTopology.ExitCompress

/-!
# Chord orientation of the inverse stereographic face coordinates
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

variable {H : Angle → Plane} {m n : ℤ}

open Flatten

theorem read_front (k : 0 < axial x) (p : Plane) :
    read p x = compress (-p + central x) := by
  rw [compute k.ne',central,abs_of_pos k]
  congr 1
  ext <;> simp only [divide,decode,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
    <;> field_simp <;> ring

theorem read_back (k : axial x < 0) (p : Plane) :
    read p x = compress (p + central x) := by
  have := k.ne
  rw [compute k.ne,central,abs_of_neg k]
  congr 1
  ext <;> simp only [divide,decode,Prod.fst_add,Prod.snd_add]
    <;> field_simp <;> ring

theorem read_view (p : Plane) {v : Space} (h : 0 < Flatten.gap p v) (k : gauge v = 1) :
    read p (outline p v) = v.1 := by
  have b := congrArg gauge (decode_eq h)
  rw [gauge_times _ h.le,k] at b
  rw [read,eq_inv_of_mul_eq_one_right b]
  have e := congrArg Prod.fst (decode_eq h)
  refine Eq.trans ?_ e
  ext <;> simp [times,divide,mul_comm]

def parity (b : Bool) : ℤ := if b then -1 else 1

theorem read_degree (p : Plane) (c : Continuous F) (i : Function.Injective F)
    (q : axial x ≠ 0) (k : ∀ u, 0 < axial x * axial (F u))
    (l : axial x < 0 → ∀ u, stable x (F u)) :
    Degree F (read p ∘ F) (parity (decide (axial x < 0))) := by
  rcases lt_or_gt_of_ne q with t|t
  · have a (u) : axial (F u) < 0 := neg_of_mul_pos_right (k u) t.le
    have d := (inversion c i (l t)).chain (outside a c i)
    have w := Degree.translate d.cont d.inj p
    have y := (d.chain w).chain (compression w.cont w.inj)
    have e : read p ∘ F = compress ∘ (fun u => p + (central ∘ F) u) :=
      funext fun u => read_back (a u) p
    rw [e]
    simpa [t,parity] using y
  have a (u) : 0 < axial (F u) := pos_of_mul_pos_right (k u) t.le
  have d := inside a c i
  have w := Degree.translate d.cont d.inj (-p)
  have y := (d.chain w).chain (compression w.cont w.inj)
  have e : read p ∘ F = compress ∘ (fun u => -p + (central ∘ F) u) :=
    funext fun u => read_front (a u) p
  rw [e]
  simpa [t.not_gt,parity] using y

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
