import ArborescentTopology.CollarAgreement

/-!
# Deducing standard coordinates from a locally injective planar strip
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

def Branch (F : Angle × ℝ → Plane) (g : Angle → ℝ) (x : ℝ) (f : ℝ × Plane → Space) :=
  ∀ᶠ v : ℝ × Plane in 𝓝 (x,0), stack F g (phase v.1,v.2) = f v

def Junction (F : Angle × ℝ → Plane) (g : Angle → ℝ) (x y : ℝ) (b : Bool) :=
  ∃ (P : Plane) (h l : ℝ), Branch F g x (horizontalAt P x h) ∧
    Branch F g y (verticalAt P y l) ∧ h ≠ l ∧ b = decide (l < h)

structure Prepared (F : Angle × ℝ → Plane) (g : Angle → ℝ) (u : Visit n → ℝ)
    (t : Fin n → Bool) (w : Space) (a d : ℝ) : Prop extends Immersed F where
  height : Continuous g
  proj : ∀ z z', F (z,0) = F (z',0) → z = z' ∨ Meeting u z z' ∨ Meeting u z' z
  patch : ∀ i, Junction F g (u (i,false)) (u (i,true)) (t i)
  start : 0 ≤ a
  interval : a < d
  finish : d ≤ 2
  strip : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ Ioo a d, ∀ v : Plane, dist v 0 ≤ r →
    stack F g (phase x,v) = Twists.diagonal w x v
  travel : ∀ᶠ r in 𝓝[>] (0:ℝ), LocalOrder (stack F g ∘ centered r 0)

theorem Junction.separate {b : Bool} (k : Junction F g x y b) :
    g (phase x) ≠ g (phase y) := by
  obtain ⟨P,h,l,v,j,u,_⟩ := k
  have b := congrArg Prod.snd v.self_of_nhds
  have c := congrArg Prod.snd j.self_of_nhds
  simp only [stack,horizontalAt,verticalAt,Prod.snd_zero,add_zero] at b c
  rwa [b,c]

theorem Prepared.unique (p : Prepared F g u t w a d) : Function.Injective (line F g) := by
  intro z y e
  have h : g z = g y := congrArg Prod.snd e
  rcases p.proj z y (congrArg Prod.fst e) with l|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact l
  · exact ((p.patch i).separate h).elim
  exact ((p.patch i).separate h.symm).elim

theorem Branch.agrees {f : ℝ × Plane → Space} (h : Branch F g x f)
    (e : Extends A F g r) (k : 0 < r) : AgreesAt A x f := by
  filter_upwards [h,(continuous_snd.tendsto (x,(0:Plane))) (Metric.ball_mem_nhds _ k)] with v l m
  exact (e _ (Metric.mem_ball.mp m).le).trans l

theorem Prepared.standard (p : Prepared F g u t w a d) :
    ∃ A : Frame, A.knot = Brown.embedPt ∘ line F g ∧ Standard A u t w a d := by
  obtain ⟨A,r,k,e⟩ := p.toImmersed.frame p.height p.unique
  have v : ∀ᶠ s in 𝓝[>] (0:ℝ), s < r :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds k)
  refine ⟨A,e.knot k,⟨⟨?_,e.parallel k p.toImmersed,?_⟩,p.start,p.interval,p.finish,?_,?_⟩⟩
  · rw [e.axis k]
    exact p.proj
  · intro i
    obtain ⟨P,h,l,b,c,q,j⟩ := p.patch i
    exact ⟨P,h,l,b.agrees e k,c.agrees e k,q,j⟩
  · filter_upwards [v,p.strip] with s h b y l z m
    exact (e _ (m.trans h.le)).trans (b y l z m)
  filter_upwards [v,p.travel,self_mem_nhdsWithin] with s h b l
  rwa [e.rail l h.le]

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
