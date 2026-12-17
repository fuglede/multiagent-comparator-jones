import ArborescentTopology.CollarOpen

/-!
# Thickening the planar strips by a continuous height function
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

def Local (F : Angle × ℝ → Plane) (p : Angle × ℝ) :=
  ∃ U ∈ 𝓝 p, InjOn F U

structure Immersed (F : Angle × ℝ → Plane) : Prop where
  cont : Continuous F
  local_inj : ∀ z, Local F (z,0)

theorem Immersed.open_near (p : Immersed F) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ z, Local F (z,h) := by
  refine uniform_test fun z => ?_
  obtain ⟨U,u,t⟩ := p.local_inj z
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr u)] with y h
  exact ⟨U,mem_interior_iff_mem_nhds.mp h,t⟩

def stack (F : Angle × ℝ → Plane) (g : Angle → ℝ) (p : Normal) : Space :=
  (F (p.1,p.2.1),g p.1 + p.2.2)

def line (F : Angle × ℝ → Plane) (g : Angle → ℝ) (z : Angle) :=
  (F (z,0),g z)

theorem stack_cont (p : Continuous F) (q : Continuous g) :
    Continuous (stack F g) :=
  (p.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    ((q.comp continuous_fst).add continuous_snd.snd)

theorem stack_same (p : Immersed F) (g : Angle → ℝ) (z : Angle) :
    ∀ᶠ v : Normal × Normal in 𝓝 ((z,0),(z,0)),
      stack F g v.1 = stack F g v.2 → v.1 = v.2 := by
  let f (v : Normal) := (v.1,v.2.1)
  have t : Continuous f := continuous_fst.prodMk continuous_snd.fst
  obtain ⟨U,a,l⟩ := p.local_inj z
  filter_upwards [((t.comp continuous_fst).tendsto ((z,(0:Plane)),(z,(0:Plane)))) a,
    ((t.comp continuous_snd).tendsto ((z,(0:Plane)),(z,(0:Plane)))) a] with v b d h
  have k : f v.1 = f v.2 := l b d (congrArg Prod.fst h)
  have e : v.1.1 = v.2.1 := congrArg (Prod.fst (β:=ℝ)) k
  have u : g v.1.1 + v.1.2.2 = g v.2.1 + v.2.2.2 := congrArg Prod.snd h
  rw [e] at u
  exact Prod.ext e (Prod.ext (congrArg Prod.snd k) (add_left_cancel u))

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
