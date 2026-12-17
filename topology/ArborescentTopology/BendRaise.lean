import ArborescentTopology.BendRim

/-!
# Raise and lower the visit intervals while maintaining the marked height order
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

def liftAt (F : Angle → Space) (h : Angle → ℝ) (a : Angle) := ((F a).1,h a)

def Ordered (m : Visit n → Angle) (s : Fin n → Bool) (h : Angle → ℝ) :=
  ∀ k, 0 < sign (upper s k) * h (m k)

theorem ordered_marked {h} (p : Marked F m s) (c : Continuous h) (e : Ordered m s h) :
    Marked (liftAt F h) m s := by
  refine ⟨p.cont.fst.prodMk c,p.distinct,p.fibers,p.crosses,fun i => ?_⟩
  have a := e (i,false)
  have b := e (i,true)
  change h (m (i,false)) ≠ h (m (i,true)) ∧ s i = decide (h (m (i,true)) < h (m (i,false)))
  cases k : s i <;> simp [upper,k,sign] at a b ⊢ <;> constructor <;> linarith

def rise (b : Bool) (d t : ℝ) := sign b * (2-t/d)

theorem rise_final (b) (l : 0 < d) : rise b d d = sign b := by
  rw [rise,div_self l.ne']
  ring

structure Raised (z : α → Angle) (o : α → Bool) (d : ℝ) (h : Angle → ℝ) : Prop where
  cont : Continuous h
  low : ∀ a ∈ outside z d, |h a| ≤ 1
  high : ∀ k u, u ∈ Icc 0 d → h (branch z k u) = rise (o k.1) d u

theorem Windows.raise [Finite α] (w : Windows z m d) (p : Function.Injective m)
    (e : ∀ i j, z i = m j → o i = upper s j) :
    ∃ h, Raised z o d h ∧ Ordered m s h := by
  obtain ⟨a,c,l,b,q⟩ := w.rim p s o
  obtain ⟨h,t,v,f⟩ := w.glue (B:=fun k => rise (o k.1) d) c
    (by intro k;unfold rise;fun_prop) (fun _ _ _ => rfl)
    (by intro k;rw [q,rise_final _ w.pos])
  refine ⟨h,⟨t,fun y j => by rw [v j];exact l y,f⟩,fun j => ?_⟩
  rcases Bend.cover z d (m j) with y|⟨k,u,y,g⟩
  · rw [v y,b]
    cases upper s j <;> norm_num [sign]
  obtain rfl := w.only_center y g
  have u : z k.1 = m j := by simpa [branch,point_zero] using g
  have r := f k 0 y
  rw [g,e _ _ u] at r
  rw [r]
  cases upper s j <;> norm_num [rise,sign]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
