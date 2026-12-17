import ArborescentTopology.TwistOnFrame

/-!
# Regularity of the whole drawing after the rotations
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

def GoodAt (G : Source → Space) (z : Source) :=
  ∃ r : ℝ, 0 < r ∧ ∃ b, Travels (alongAxis G z .x) r b ∨ Travels (alongAxis G z .y) r b

theorem travel_of_eq {f g : ℝ → ℝ} (t : Travels f r b) (p : s ≤ r)
    (e : ∀ l ∈ Ioo (-s) s, f l = g l) : Travels g s b := by
  have v := Ioo_subset_Ioo (neg_le_neg p) p
  cases b <;> intro i a j d h <;> rw [← e i a,← e j d] <;> exact t (v a) (v d) h

theorem GoodAt.congr {H : Source → Space} {z : Source} (p : GoodAt G z)
    (t : G =ᶠ[𝓝 z] H) : GoodAt H z := by
  obtain ⟨r,k,b,d⟩ := p
  have a : Continuous (shift z) := shift_continuous.comp (continuous_const.prodMk continuous_id)
  have f : ∀ᶠ x in 𝓝 (0:ℝ), G (shift z x) = H (shift z x) :=
    (a.tendsto 0).eventually (by rwa [shift_zero])
  obtain ⟨s,w,e⟩ := Metric.eventually_nhds_iff.mp f
  have l (q : Sampling.Axis) (x : ℝ) (u : x ∈ Ioo (-(min r s)) (min r s)) :
      alongAxis G z q x = alongAxis H z q x := by
    have m : dist x (0:ℝ) < min r s := by simpa only [Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using u
    exact congrArg q.get (e (m.trans_le (min_le_right _ _)))
  exact ⟨_,lt_min k w,b,d.imp (fun g => travel_of_eq g (min_le_left _ _) (l _))
    (fun g => travel_of_eq g (min_le_left _ _) (l _))⟩

theorem Fits.regular [Nonempty (Fin m)] (h : Fits r c a d) (l : sum t = 2*n)
    (p : DiagonalOn A w r a d) (u : LocalOrder (rail A r 0)) :
    LocalOrder (drawing A r c t) := by
  intro z
  by_cases m : origin z ∈ phase '' Ioo a d
  · obtain ⟨x,g,e⟩ := m
    have q : strandAt z.1 x = z := by rw [strandAt,e,source_of]
    rcases (h.strip p t).rises g z.1 with k|k <;> obtain ⟨s,v,o⟩ := k.travel <;> rw [q] at o
    · exact ⟨s,v,_,.inl o⟩
    exact ⟨s,v,_,.inr o⟩
  apply GoodAt.congr (u z)
  filter_upwards [origin_cont.continuousAt.eventually (h.off l m)] with y e
  rw [drawing,rail_at,rail_at,normalAt,normalAt,e]
  rfl

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
