import ArborescentTopology.CollarFrame

/-!
# A global frame agreeing exactly with the given strip near the core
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

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

open Twists Screen.Bracket

variable {A : Frame} {n : ℕ} {u : Visit n → ℝ} {t : Fin n → Bool}
    {w : Space} {a d : ℝ}

def Extends (A : Frame) (F : Angle × ℝ → Plane) (g : Angle → ℝ) (r : ℝ) :=
  ∀ z : Normal, dist z.2 0 ≤ r → A.place z = stack F g z

theorem Immersed.frame (p : Immersed F) (q : Continuous g) (k : Function.Injective (line F g)) :
    ∃ (A : Frame) (r : ℝ), 0 < r ∧ Extends A F g r := by
  obtain ⟨r,h,l⟩ := radius p q k
  refine ⟨Collar.frame p q h l,r,h,fun z v => ?_⟩
  change stack F g (z.1,narrowPlane r z.2) = _
  rw [fixes h v]

theorem Extends.axis (e : Extends A F g r) (k : 0 < r) :
    A.axis = line F g := by
  funext z
  rw [Frame.axis,Function.comp_apply,e (core z) (by simpa [core] using k.le)]
  simp [stack,core,line]

theorem Extends.knot (e : Extends A F g r) (k : 0 < r) :
    A.knot = Brown.embedPt ∘ line F g :=
  congrArg (Brown.embedPt ∘ ·) (e.axis k)

theorem Extends.rail (e : Extends A F g r) (k : 0 < s) (h : s ≤ r) :
    Twists.rail A s 0 = stack F g ∘ centered s 0 := by
  funext z
  rw [rail_at,Function.comp_apply]
  have u := centered_at s 0 z.1 (origin z)
  rw [source_of] at u
  rw [u]
  exact e _ ((normal_small k _ _ _).trans h)

theorem Extends.near (e : Extends A F g r) (k : 0 < r) (z : Angle) :
    A.place =ᶠ[𝓝 (z,(0:Plane))] stack F g := by
  have p := continuous_snd.tendsto (z,(0:Plane))
  filter_upwards [p (Metric.ball_mem_nhds _ k)] with v h
  exact e v (Metric.mem_ball.mp h).le

theorem Extends.parallel (e : Extends A F g r) (k : 0 < r) (p : Immersed F) (z : Angle) :
    ParallelAt A z := by
  let f (v : Normal) := (v.1,v.2.1)
  have t : Continuous f := continuous_fst.prodMk continuous_snd.fst
  obtain ⟨U,a,l⟩ := p.local_inj z
  have w := (e.near k z).and ((t.tendsto (z,0)).eventually a)
  filter_upwards [(continuous_fst.tendsto ((z,(0:Plane)),(z,(0:Plane)))).eventually w,
    (continuous_snd.tendsto ((z,(0:Plane)),(z,(0:Plane)))).eventually w] with v b d h
  rw [b.1,d.1] at h
  exact Prod.mk.inj (l b.2 d.2 h : f v.1 = f v.2)

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
