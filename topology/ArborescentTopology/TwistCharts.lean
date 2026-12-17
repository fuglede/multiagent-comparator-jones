import ArborescentTopology.TwistStrip

/-!
# The two linear branches realize the prescribed crossing at every twist center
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

open Winding

variable {F : Angle → Angle} {n : ℤ}

namespace Twists

variable {x y u : ℝ} {m : ℕ} {t : Fin m → Bool}

variable {c : Fin m → ℝ} {a d : ℝ} {i j : Fin m}

variable {G : Source → Space} {w : Space} {b : Bool}

theorem near_center (h : 0 < r) (x : ℝ) (b : Bool) :
    ∀ᶠ u in 𝓝 (0:ℝ), x+sign b*u ∈ Icc (x-r) (x+r) := by
  have v : Continuous (fun u : ℝ => x+sign b*u) := by fun_prop
  exact v.continuousAt.eventually (Icc_mem_nhds (by simp [h]) (by simp [h]))

def rowMark (c : Fin m → ℝ) (t : Fin m → Bool) (i : Fin m) :=
  strandAt (rowCopy t i) (c i)

def columnMark (c : Fin m → ℝ) (t : Fin m → Bool) (i : Fin m) :=
  strandAt (!(rowCopy t i)) (c i)

theorem Strip.cross (p : Strip G r c t w a d) (i : Fin m) :
    LinearCross G (rowMark c t i) (columnMark c t i)
      (!(rowCopy t i)) (rowCopy t i) (!(t i)) := by
  refine ⟨w.1.1 + c i,w.1.2 + c i,2,2,by norm_num,by norm_num,?_,?_,?_⟩
  · filter_upwards [near_center p.pos (c i) (!(rowCopy t i))] with u hu
    rw [rowMark,strand_shift,p.row hu]
    apply Prod.ext
    · dsimp only
      ring
    rfl
  · filter_upwards [near_center p.pos (c i) (rowCopy t i)] with u hu
    rw [columnMark,strand_shift,Bool.not_not,p.column hu]
    apply Prod.ext
    · rfl
    dsimp only
    ring
  rw [rowMark,columnMark,p.eval _ (p.center i),p.eval _ (p.center i)]
  simpa only [diagonal,ne_eq,add_right_inj,add_lt_add_iff_left] using p.priority t i

theorem Strip.fiber (p : Strip G r c t w a d) (u : x ∈ Ioo a d) (v : y ∈ Ioo a d)
    {b e : Bool} (k : (G (strandAt b x)).1 = (G (strandAt e y)).1) :
    x = y ∧ (b = e ∨ ∃ i, x = c i) := by
  rw [p.eval _ u,p.eval _ v,diagonal,diagonal,Prod.mk.injEq] at k
  have h : x = y := by linarith [k.1,k.2]
  subst y
  refine ⟨rfl,or_iff_not_imp_left.mpr fun l => ?_⟩
  apply (p.coincide t ⟨p.lower.trans u.1.le,u.2.trans_le p.upper⟩).mp
  cases b <;> cases e <;> first | contradiction | linarith [k.1]

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
