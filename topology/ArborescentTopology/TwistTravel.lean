import ArborescentTopology.TwistMonotone

/-!
# Local monotone travel also holds at the joins of the half twists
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

def Rises (G : Source → Space) (b : Bool) (x : ℝ) (s : Sampling.Axis) :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (x,x), z.1 < z.2 →
    s.get (G (strandAt b z.1)) < s.get (G (strandAt b z.2))

theorem Strip.rises [Nonempty (Fin m)] (p : Strip G r c t w a d)
    (u : x ∈ Ioo a d) (b) : Rises G b x .x ∨ Rises G b x .y := by
  obtain ⟨i,q⟩ := p.closest x
  have v := q.eventually.and (isOpen_Ioo.eventually_mem u)
  have f : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,x),
      (Near r c i z.1 ∧ z.1 ∈ Ioo a d) ∧ (Near r c i z.2 ∧ z.2 ∈ Ioo a d) :=
    ((continuous_fst.tendsto (x,x)).eventually v).and ((continuous_snd.tendsto (x,x)).eventually v)
  have l (y) (k : y ∈ Ioo a d) : y ∈ Ico (0:ℝ) 2 :=
    ⟨p.lower.trans k.1.le,k.2.trans_le p.upper⟩
  rcases cases_copy b (rowCopy t i) with rfl|rfl
  · left
    filter_upwards [f] with z h j
    rw [p.eval _ h.1.2,p.eval _ h.2.2]
    simp only [Sampling.Axis.get,diagonal]
    linarith [(h.1.1.mono h.2.1 p.pos (l _ h.1.2) (l _ h.2.2) j t).1]
  right
  filter_upwards [f] with z h j
  rw [p.eval _ h.1.2,p.eval _ h.2.2]
  simp only [Sampling.Axis.get,diagonal]
  linarith [(h.1.1.mono h.2.1 p.pos (l _ h.1.2) (l _ h.2.2) j t).2]

theorem Rises.travel {s : Sampling.Axis} (p : Rises G b x s) :
    ∃ r : ℝ, 0 < r ∧ Travels (alongAxis G (strandAt b x) s) r (!b) := by
  obtain ⟨r,h,w⟩ := Metric.eventually_nhds_iff.mp p
  have v (z : ℝ) (u : z ∈ Ioo (-r) r) :
      dist (x+sign (!b)*z) x < r := by
    cases b <;> simpa [Real.dist_eq,sign,abs_lt] using u
  have k (j) (l : j ∈ Ioo (-r) r) (y) (u : y ∈ Ioo (-r) r) :=
    w (y:=(x+sign (!b)*j,x+sign (!b)*y)) (by rw [Prod.dist_eq];exact max_lt (v _ l) (v _ u))
  refine ⟨r,h,?_⟩
  cases b <;> intro i a j d e <;> rw [alongAxis,alongAxis,strand_shift,strand_shift]
  · exact k i a j d (by simpa [sign])
  exact k j d i a (by simp [sign];linarith)

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
