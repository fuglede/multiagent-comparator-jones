import ArborescentTopology.OffChange

/-!
# Reversing the exponent and centering an affine meridian
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]
variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {φ : Motion T →* G} {H : Subgroup G} {A : Set X}
    {c : Cochain X (Motion T)} {f : X → G} {K : Set RoundThree}

def NoFixed (T : E ≃ₗ[ℚ] E) := ∀ x, T x = x → x = 0

theorem NoFixed.inv (u : NoFixed T) : NoFixed T⁻¹ := by
  intro x h
  exact u _ ((T.symm_apply_eq.mp h).symm)

def switch (T : E ≃ₗ[ℚ] E) : Motion T →* Motion T⁻¹ where
  toFun x := ⟨-x.power,x.shift⟩
  map_mul' x y := by
    refine Motion.ext (neg_add _ _) ?_
    change x.shift + (T ^ x.power) y.shift = x.shift + (T⁻¹ ^ (-x.power)) y.shift
    rw [inv_zpow,zpow_neg,inv_inv]
  map_one' := Motion.ext neg_zero rfl

theorem Large.switch {H : Subgroup (Motion T⁻¹)} (t : Large (H.comap (Coloring.switch T))) : Large H := by
  obtain ⟨x,u,v⟩ := t.2
  have b : ((Coloring.switch T x)⁻¹).power = 1 := by
    change - -x.power = 1
    rw [v,neg_neg]
  have d := H.inv_mem (show Coloring.switch T x ∈ H from u)
  refine ⟨⟨⟨_,d,by rw [b];exact one_ne_zero⟩,fun L m => ?_⟩,_,d,b⟩
  exact t.1.2 L fun z p j => m (Coloring.switch T z) p (by change -z.power = 0;rw [j,neg_zero])

theorem Spanning.switch (h : Spanning A c) : Spanning A (pushTo (Coloring.switch T) c) := by
  intro G _ φ H f m x k
  apply Large.switch
  exact h (φ.comp (Coloring.switch T)) H f m x k

def linear (T : E ≃ₗ[ℚ] E) (i : ℤ) : Motion T := ⟨i,0⟩

theorem linear_mul (T : E ≃ₗ[ℚ] E) (i j : ℤ) :
    linear T i * linear T j = linear T (i+j) := by
  refine Motion.ext rfl ?_
  rw [Motion.shift_mul]
  simp [linear]

theorem NoFixed.center [FiniteDimensional ℚ E] (u : NoFixed T)
    (g : Motion T) (p : g.power = 1) :
    ∃ v : Motion T, g * v = v * linear T 1 := by
  let f := (LinearMap.id : E →ₗ[ℚ] E) - T.toLinearMap
  have d : Function.Injective f := by
    intro x y h
    have t : x - T x = y - T y := h
    apply sub_eq_zero.mp
    apply u
    rw [map_sub]
    rw [sub_eq_sub_iff_sub_eq_sub] at t
    exact t.symm
  obtain ⟨v,q⟩ := LinearMap.injective_iff_surjective.mp d g.shift
  change v - T v = g.shift at q
  refine ⟨⟨0,v⟩,Motion.ext ?_ ?_⟩
  · change g.power + 0 = 0 + 1
    rw [p,add_zero,zero_add]
  rw [Motion.shift_mul,Motion.shift_mul,p,zpow_one]
  simp [linear,← q]

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
