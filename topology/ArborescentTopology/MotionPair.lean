import ArborescentTopology.OpenAlign

/-!
# Embedding two affine groups with a common linear exponent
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

variable {R : Type} [AddCommGroup R] [Module ℚ R] {U : R ≃ₗ[ℚ] R}

variable {A B : Set Ball} {k : Cochain Boundary ℤ}

theorem NoFixed.pair (a : NoFixed T) (b : NoFixed U) : NoFixed (T.prodCongr U) := by
  intro x p
  exact Prod.ext (a x.1 (congrArg Prod.fst p)) (b x.2 (congrArg Prod.snd p))

theorem pair_power (T : E ≃ₗ[ℚ] E) (U : R ≃ₗ[ℚ] R) (n : ℤ) :
    (T.prodCongr U)^n = (T^n).prodCongr (U^n) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero,zpow_zero];rfl
  | succ i ih => rw [zpow_add_one,zpow_add_one,zpow_add_one,ih];rfl
  | pred i ih => rw [zpow_sub_one,zpow_sub_one,zpow_sub_one,ih];rfl

def includeL (T : E ≃ₗ[ℚ] E) (U : R ≃ₗ[ℚ] R) : Motion T →* Motion (T.prodCongr U) where
  toFun x := ⟨x.power,(x.shift,0)⟩
  map_mul' x y := by
    refine Motion.ext rfl ?_
    change ((x*y).shift, (0:R)) =
      (x.shift, (0:R)) + ((T.prodCongr U) ^ x.power) (y.shift,0)
    rw [Motion.shift_mul,pair_power,LinearEquiv.prodCongr_apply]
    simp
  map_one' := rfl

def includeR (T : E ≃ₗ[ℚ] E) (U : R ≃ₗ[ℚ] R) : Motion U →* Motion (T.prodCongr U) where
  toFun x := ⟨x.power,(0,x.shift)⟩
  map_mul' x y := by
    refine Motion.ext rfl ?_
    change ((0:E), (x*y).shift) =
      ((0:E),x.shift) + ((T.prodCongr U) ^ x.power) (0,y.shift)
    rw [Motion.shift_mul,pair_power,LinearEquiv.prodCongr_apply]
    simp
  map_one' := rfl

theorem Large.pair {H : Subgroup (Motion (T.prodCongr U))}
    (a : Large (H.comap (includeL T U))) (b : Large (H.comap (includeR T U))) :
    Large H := by
  obtain ⟨x,l,t⟩ := a.2
  have v : includeL T U x ∈ H := l
  have p : (includeL T U x).power = 1 := t
  refine ⟨⟨⟨_,v,p.trans_ne one_ne_zero⟩,fun L h => ?_⟩,_,v,p⟩
  have m := a.1.2 (L.comap (LinearMap.inl ℚ E R))
    fun y k q => h (includeL T U y) k q
  have n := b.1.2 (L.comap (LinearMap.inr ℚ E R))
    fun y k q => h (includeR T U y) k q
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨u,w⟩
  have d : (u,(0:R)) ∈ L := (Submodule.eq_top_iff'.mp m) u
  have e : ((0:E),w) ∈ L := (Submodule.eq_top_iff'.mp n) w
  simpa using L.add_mem d e

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
