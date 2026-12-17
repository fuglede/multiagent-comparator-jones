import ArborescentTopology.ExitSweep

/-!
# Angular comparisons under changes of coordinates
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

structure Degree (F G : Angle → Plane) (n : ℤ) : Prop where
  cont : Continuous G
  inj : Function.Injective G
  lift : Sense.Log (fun p : Pairs => arg (difference G p) - n • arg (difference F p))

theorem difference_cont (c : Continuous F) : Continuous (difference F) :=
  (c.comp continuous_subtype_val.snd).sub (c.comp continuous_subtype_val.fst)

theorem Degree.chain (p : Degree F G m) (q : Degree G H n) : Degree F H (n*m) := by
  obtain ⟨f,c,a⟩ := p.lift
  obtain ⟨g,b,d⟩ := q.lift
  refine ⟨q.cont,q.inj,_,b.add (c.zsmul n),fun z => ?_⟩
  change phaseMap (g z + n • f z) = _
  rw [map_add,map_zsmul]
  change phase (g z) + n • phase (f z) = _
  simp only [a,d,smul_sub,mul_smul,sub_add_sub_cancel]

theorem Degree.coordinates {e : Plane ≃ₜ Plane} (h : Sense.Degree e n)
    (c : Continuous F) (i : Function.Injective F) : Degree F (e ∘ F) n := by
  let f (z : Pairs) : Sense.Pairs := ⟨(F z.val.2,F z.val.1),i.ne z.prop.symm⟩
  have t : Continuous f :=
    ((c.comp continuous_subtype_val.snd).prodMk (c.comp continuous_subtype_val.fst)).subtype_mk _
  obtain ⟨g,b,v⟩ := h
  exact ⟨e.continuous.comp c,e.injective.comp i,_,b.comp t,fun z => v (f z)⟩

theorem Degree.translate (c : Continuous F) (i : Function.Injective F) (x : Plane) :
    Degree F (fun a => x+F a) 1 :=
  ⟨continuous_const.add c, fun _ _ h => i (add_left_cancel h),fun _ => 0,continuous_const,
    fun z => by simp [difference,show phase 0 = 0 from rfl]⟩

theorem Degree.compare (h : Degree F G 1) (c : Continuous F) (i : Function.Injective F) :
    ∃ l, Compared G F l := by
  obtain ⟨l,b,v⟩ := h.lift
  exact ⟨l,h.cont,c,h.inj,i,b,fun p => by simp only [v,one_smul,correction]⟩

theorem Degree.homotopy (h : Degree F G n) (c : Continuous H) (i : Function.Injective H)
    {A : I × Pairs → Plane} (b : Continuous A) (l : ∀ x, A x ≠ 0)
    (u : ∀ x, A (0,x) = difference G x) (v : ∀ x, A (1,x) = difference H x)
    (f : Continuous F) (j : Function.Injective F) : Degree F H n := by
  let L (w : I × Pairs) := arg (A w) - n • arg (difference F w.2)
  have k : Continuous L := (Sense.arg_of b l).sub
    (((Sense.arg_of (difference_cont f) (difference_ne j)).comp continuous_snd).zsmul n)
  have p : Sense.Log (fun x => L (0,x)) := by simpa only [L,u] using h.lift
  exact ⟨c,i,by simpa only [L,v] using Sense.shift k p⟩

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
