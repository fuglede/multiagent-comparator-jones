import ArborescentTopology.TwistTravel

/-!
# The rotated parallel agrees locally with the original parallel outside the strip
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

variable {A : Frame} {z : Angle}

structure Fits (r : ℝ) (c : Fin m → ℝ) (a d : ℝ) : Prop extends Spaced r c where
  lower : 0 ≤ a
  upper : d ≤ 2
  width : a < d
  start_in : ∀ i, a < c i-r
  finish : ∀ i, c i+r < d

def rotation (r : ℝ) (c : Fin m → ℝ) (t) := circular (schedule r c t)

theorem Fits.cont (h : Fits r c a d) (l : sum t = 2*n) : Continuous (rotation r c t) :=
  circular_cont (schedule_cont ..) (h.ends l)

theorem Fits.off [Nonempty (Fin m)] (h : Fits r c a d) (l : sum t = 2*n)
    (j : z ∉ phase '' Ioo a d) : ∀ᶠ y in 𝓝 z, rotation r c t y = 0 := by
  obtain ⟨i,u⟩ := Finite.exists_min c
  obtain ⟨k,v⟩ := Finite.exists_max c
  have b : z ∉ phase '' Icc (c i-r) (c k+r) :=
    fun m => j (image_mono (Icc_subset_Ioo (h.start_in i) (h.finish k)) m)
  filter_upwards [(isCompact_Icc.image phase_quotient.continuous).isClosed.isOpen_compl.mem_nhds b]
    with y e
  obtain ⟨x,g,rfl⟩ := fundamental y
  rw [rotation,circular_at _ g]
  by_cases f : x ≤ c i-r
  · rw [h.before t (fun w => f.trans (sub_le_sub (u w) le_rfl))]
    rfl
  have q : c k+r < x := not_le.mp (fun t => e ⟨x,⟨(not_le.mp f).le,t⟩,rfl⟩)
  rw [h.after t (fun w => (add_le_add_left (v w) _).trans q.le),l]
  exact phase_iff.mpr ⟨n,by push_cast;ring⟩

theorem Fits.initial (h : Fits r c a d) (v : x ∈ Ioo (0:ℝ) a) (t) :
    rotation r c t (phase x) = 0 := by
  have p : x < 2 := (v.2.trans h.width).trans_le h.upper
  rw [rotation,circular_at _ ⟨v.1.le,p⟩,h.before t (fun i => (v.2.trans (h.start_in i)).le)]
  rfl

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
