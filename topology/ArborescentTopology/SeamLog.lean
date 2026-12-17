import ArborescentTopology.RestrictPeriods

/-!
# Real lifts on the entire intersection of the torus with a simply connected side
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
attribute [local instance] Branched.two_pos

def root (x : Angle) := Function.surjInv phase_quotient.surjective x

theorem root_phase (x) : phase (root x) = x :=
  Function.rightInverse_surjInv phase_quotient.surjective x

def residual (x : Angle) := root x - 2 * ((winding 1 (root x) : ℤ) : ℝ)

theorem residual_phase (r : ℝ) :
    residual (phase r) = r - 2 * ((winding 1 r : ℤ) : ℝ) := by
  obtain ⟨k,d⟩ := phase_iff.mp (root_phase (phase r))
  rw [residual,d,winding_period,zsmul_eq_mul,mul_one]
  push_cast
  ring

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

theorem real_lift {f : X → Angle} (a : Continuous f)
    (s : Exact (pull (turnCount (1:ℤ)) f)) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, phase (g x) = f x := by
  obtain ⟨b,t⟩ := s
  let g x := residual (f x) + 2 * (b x : ℝ)
  have e (x) (r) (k : phase r = f x) :
      g x = r + 2 * ((b x - winding (1:ℤ) r : ℤ) : ℝ) := by
    unfold g
    rw [← k,residual_phase]
    push_cast
    ring
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,fun x => ?_⟩
  · intro x
    let j := circle_cover.isLocalHomeomorph
    let u := j.localInverseAt (root (f x))
    have m : f x ∈ u.source := by
      have := j.apply_self_mem_localInverseAt_source (x := root (f x))
      rwa [root_phase] at this
    have l : ContinuousAt (u ∘ f) x := (u.continuousAt m).comp a.continuousAt
    have p : PotentialAt (pull (turnCount (1:ℤ)) (phase ∘ u ∘ f))
        (winding 1 ∘ u ∘ f) x := (winding_potential 1 _).pullback l rfl
    let c := b x - winding (1:ℤ) (u (f x))
    apply (l.add (continuousAt_const (y := 2*(c:ℝ)))).congr_of_eventuallyEq
    filter_upwards [a.continuousAt (u.open_source.mem_nhds m),t x,p] with y i d v
    have w : phase (u (f y)) = f y := j.apply_localInverseAt_of_mem i
    have z : phase (u (f x)) = f x := j.apply_localInverseAt_of_mem m
    simp only [pull,Function.comp_apply,w,z] at v
    rw [e y _ w,show b y - winding (1:ℤ) (u (f y)) = c by
      unfold c
      change turnCount 1 (f x) (f y) = _ at d
      omega]
    rfl
  exact (phase_iff.mpr ⟨_,e x _ (root_phase _)⟩).trans (root_phase _)

theorem torus_lift [PathConnectedSpace W] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (s : Periods.Small W) (i : C(Torus,W)) (v : Injects i.continuous)
    (u : C(Y,W)) (f : C(X,Torus)) (g : C(X,Y)) (d : ∀ z, i (f z) = u (g z)) :
    ∃ l : X → Plane, Continuous l ∧ ∀ z, wrap (l z) = f z := by
  have := torus_extension.local_paths
  have m (q : Torus → Angle) (a : Continuous q) :
      ∃ l : X → ℝ, Continuous l ∧ ∀ z, phase (l z) = q (f z) :=
    real_lift (a.comp f.continuous)
      (restrict_periods s i v u f g d ((turn_closed (1:ℤ)).pullback a))
  obtain ⟨l,c,e⟩ := m Prod.fst continuous_fst
  obtain ⟨r,k,b⟩ := m Prod.snd continuous_snd
  exact ⟨fun z => (l z,r z),c.prodMk k,fun z => Prod.ext (e z) (b z)⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
