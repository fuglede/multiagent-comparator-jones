import ArborescentTopology.BendRaise

/-!
# The new heights give two distinct points on every slice below a cap tip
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

def offset (d : ℝ) (t : I) := d * (1-t.val)

theorem offset_pos (k : 0 < d) {t : I} (l : t ≠ 1) : 0 < offset d t :=
  mul_pos k (sub_pos.mpr (lt_of_le_of_ne t.prop.2 (fun h => l (Subtype.ext h))))

theorem offset_mem (k : 0 < d) (t) : offset d t ∈ Icc 0 d :=
  ⟨mul_nonneg k.le (sub_nonneg.mpr t.prop.2),
    mul_le_of_le_one_right k.le (sub_le_self _ t.prop.1)⟩

theorem offset_onto (k : 0 < d) (h : u ∈ Icc 0 d) : ∃ t, offset d t = u := by
  let t : I := ⟨1-u/d,sub_nonneg.mpr ((div_le_iff₀ k).mpr (by simpa using h.2)),
    sub_le_self _ (div_nonneg h.1 k.le)⟩
  refine ⟨t,?_⟩
  change d * (1-(1-u/d)) = u
  rw [sub_sub_cancel,mul_div_cancel₀ _ k.ne']

theorem rise_offset (k : 0 < d) (b t) : rise b d (offset d t) = pin b t := by
  rw [rise,offset,mul_div_cancel_left₀ _ k.ne',pin]
  ring

def slice (F : Angle → Space) (z : α → Angle) (d : ℝ) (i : α) (b : Bool) (t : I) :=
  (F (branch z (i,b) (offset d t))).1

theorem Windows.peak (w : Windows z m d) (p : Marked F m s) (i) :
    Peak (slice F z d i) := by
  refine ⟨fun b => ?_,fun t k l => ?_,?_⟩
  · have c : Continuous (offset d) := by unfold offset;fun_prop
    exact p.cont.fst.comp ((point_cont (z i) b).comp c)
  · have q := offset_mem w.pos t
    have r := (offset_pos w.pos k).ne'
    rcases p.fibers _ _ l with h|⟨j,⟨a,_⟩|⟨a,_⟩⟩
    · have h' := (w.identify (k:=(i,false)) (l:=(i,true)) q q h).2.2.resolve_left r
      exact Bool.false_ne_true (congrArg Prod.snd h')
    · exact r (w.only_center (k:=(i,false)) q a)
    exact r (w.only_center (k:=(i,false)) q a)
  simp [slice,offset,branch,point_zero]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
