import ArborescentTopology.CableCharts

/-!
# A diagonal strip in a drawing and its designated crossing centers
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

def strandAt (b : Bool) (x : ℝ) : Source := (b,turnBack b (phase x))

theorem strand_shift (b : Bool) (x u : ℝ) :
    shift (strandAt b x) u = strandAt b (x+sign (!b)*u) := by
  cases b
  · simp [strandAt,shift,sign,turnBack]
    rfl
  simp [strandAt,shift,sign,turnBack]
  change -phase x + phase u = -(phase x + -phase u)
  abel

def diagonal (w : Space) (x : ℝ) (v : Plane) : Space :=
  ((w.1.1+x-v.1,w.1.2+x+v.1),w.2+v.2)

structure Strip (G : Source → Space) (r : ℝ) (c : Fin m → ℝ) (t : Fin m → Bool)
    (w : Space) (a d : ℝ) : Prop extends Spaced r c where
  lower : 0 ≤ a
  upper : d ≤ 2
  start_in : ∀ i, a < c i-r
  finish : ∀ i, c i+r < d
  eval : ∀ x ∈ Ioo a d, ∀ b, G (strandAt b x) = diagonal w x (movement r c t b x)

theorem Strip.interior (p : Strip G r c t w a d) (v : x ∈ Icc (c i-r) (c i+r)) :
    x ∈ Ioo a d := ⟨(p.start_in i).trans_le v.1,v.2.trans_lt (p.finish i)⟩

theorem Strip.center (p : Strip G r c t w a d) (i : Fin m) : c i ∈ Ioo a d :=
  p.interior (i:=i) ⟨sub_le_self _ p.pos.le,le_add_of_nonneg_right p.pos.le⟩

theorem Strip.row (p : Strip G r c t w a d) (v : x ∈ Icc (c i-r) (c i+r)) :
    (G (strandAt (rowCopy t i) x)).1 = (w.1.1+2*x-c i,w.1.2+c i) := by
  rw [p.eval _ (p.interior v),diagonal,p.horizontal v]
  apply Prod.ext <;> dsimp only <;> ring

theorem Strip.column (p : Strip G r c t w a d) (v : x ∈ Icc (c i-r) (c i+r)) :
    (G (strandAt (!(rowCopy t i)) x)).1 = (w.1.1+c i,w.1.2+2*x-c i) := by
  rw [p.eval _ (p.interior v),diagonal,p.vertical v]
  apply Prod.ext <;> dsimp only <;> ring

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
