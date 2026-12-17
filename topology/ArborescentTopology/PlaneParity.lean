import ArborescentTopology.PlaneSense

/-!
# Handedness is multiplicative and invariant under a homotopy through injections
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

theorem Degree.unique (a : Degree F m) (b : Degree F n) : m = n := by
  obtain ⟨g,c,u⟩ := a
  obtain ⟨f,d,v⟩ := b
  apply sub_eq_zero.mp
  apply zero_degree ((d.sub c).comp base_cont)
  intro x
  change phaseMap (f (base x) - g (base x)) = _
  rw [map_sub]
  change phase (f (base x)) - phase (g (base x)) = _
  simp only [u,v,polar_base,sub_sub_sub_cancel_left,sub_smul]

theorem Degree.trans (a : Degree F m) (b : Degree G n) : Degree (F.trans G) (n*m) := by
  obtain ⟨g,c,u⟩ := a
  obtain ⟨f,d,v⟩ := b
  refine ⟨_,(d.comp (onPairs_cont F)).add (c.zsmul n),fun x => ?_⟩
  change phaseMap (f (onPairs F x) + n • g x) = _
  rw [map_add,map_zsmul]
  change phase (f (onPairs F x)) + n • phase (g x) = _
  simp only [u,v,mul_smul,smul_sub,sub_add_sub_cancel]
  rfl

theorem identity : Degree (Homeomorph.refl Plane) 1 :=
  ⟨fun _ => 0,continuous_const,fun x => by
    change (0:Angle) = polar x - (1:ℤ) • polar x
    rw [one_smul,sub_self]⟩

theorem Degree.symm (a : Degree F m) : Degree F.symm m := by
  obtain ⟨n,k⟩ := degree_exists F.symm
  have t := a.trans k
  rw [Homeomorph.self_trans_symm] at t
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (t.unique identity) with b|b <;>
    rwa [← b.1.trans b.2.symm]

theorem Degree.unit (a : Degree F m) : m = 1 ∨ m = -1 := by
  have t := a.trans a.symm
  rw [Homeomorph.self_trans_symm] at t
  exact Int.eq_one_or_neg_one_of_mul_eq_one (t.unique identity)

def reverses (F : Plane ≃ₜ Plane) := decide (Degree F (-1))

theorem reversed (F : Plane ≃ₜ Plane) : reverses F = true ↔ Degree F (-1) := by simp [reverses]

theorem preserved (F : Plane ≃ₜ Plane) : reverses F = false ↔ Degree F 1 := by
  obtain ⟨n,h⟩ := degree_exists F
  rcases h.unit with rfl|rfl
  · have k : ¬Degree F (-1) := fun j => (show (1:ℤ) ≠ -1 by decide) (h.unique j)
    simp [reverses,h,k]
  have k : ¬Degree F 1 := fun j => (show (1:ℤ) ≠ -1 by decide) (j.unique h)
  simp [reverses,h,k]

theorem product (F G) : reverses (F.trans G) = (reverses F ^^ reverses G) := by
  cases a : reverses F <;> cases b : reverses G
  · exact (preserved _).mpr (((preserved _).mp a).trans ((preserved _).mp b))
  · exact (reversed _).mpr (((preserved _).mp a).trans ((reversed _).mp b))
  · exact (reversed _).mpr (((reversed _).mp a).trans ((preserved _).mp b))
  exact (preserved _).mpr (((reversed _).mp a).trans ((reversed _).mp b))

theorem inverse (F) : reverses F.symm = reverses F := by
  cases a : reverses F
  · exact (preserved _).mpr ((preserved _).mp a).symm
  exact (reversed _).mpr ((reversed _).mp a).symm

theorem preserve_by {H : I × Pairs → Plane} (c : Continuous H) (p : ∀ z, H z ≠ 0)
    (a : ∀ z, H (0,z) = delta z) (b : ∀ z, H (1,z) = delta (onPairs F z)) :
    reverses F = false := by
  apply (preserved F).mpr
  let L (z : I × Pairs) := arg (H z) - (1:ℤ) • polar z.2
  have k : Continuous L := (arg_of c p).sub ((polar_cont.comp continuous_snd).zsmul 1)
  have l : Log (fun x => L (0,x)) := by
    exact ⟨fun _ => 0,continuous_const,fun x => by
      simp [L,a,polar,phase]⟩
  simpa only [L,b,Degree,polar] using shift k l

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
