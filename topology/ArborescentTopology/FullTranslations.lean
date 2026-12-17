import ArborescentTopology.RegionLabels

/-!
# An affine representation bound from the directed projection data
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

namespace Motion

/-- The nonzero exponent and the translation span are properties of
the represented group, independent of any list of generators. -/
def Full (S : Set (Motion T)) : Prop :=
  (∃ x ∈ S, x.power ≠ 0) ∧
  ∀ L : Submodule ℚ E, (∀ x ∈ S, x.power = 0 → x.shift ∈ L) → L = ⊤

theorem Full.mono {S U : Set (Motion T)} (h : Full S) (u : S ⊆ U) : Full U :=
  ⟨by obtain ⟨x,p,t⟩ := h.1;exact ⟨x,u p,t⟩,fun L b => h.2 L fun x k => b x (u k)⟩

theorem Full.span {S : Set (Motion T)} (h : Full S) {A : Set (Motion T)}
    (p : S ⊆ Subgroup.closure A) (L : Submodule ℚ E) (g : Motion T)
    (t : L.map (T ^ g.power).toLinearMap = L)
    (u : ∀ x ∈ A, x.power = g.power ∧ x.shift - g.shift ∈ L) : L = ⊤ := by
  obtain ⟨x,b,c⟩ := h.1
  obtain ⟨k,w,_⟩ := residual t u (p b)
  have j : g.power ≠ 0 := fun r => c (by rw [w,r,zero_mul])
  exact h.2 _ fun y d e => (residual t u (p d)).translation j e

end Motion

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)}
variable {B : PlanarData π R} {c : Fin n → Bool}

namespace Coloring

variable {f : R → Motion T}

theorem shift (h : B.Coherent c) (t : Dehn B f) (w v) :
    (meridian (B.graph c) f v).shift =
      label (B.graph c) (T ^ (meridian (B.graph c) f w).power).toLinearMap (Motion.shift ∘ f) v := by
  rw [← powers h t v w,meridian,Motion.quotient]
  rfl

variable [FiniteDimensional ℚ E]

theorem dehn_bound (B : PlanarData π R) (z : 0 < n) (t : Dehn B f)
    {S : Set (Motion T)} (u : Motion.Full S)
    (m : S ⊆ Subgroup.closure {a | ∃ x y, a = f x * (f y)⁻¹}) :
    finrank ℚ E + seifertCount π ≤ n+1 := by
  obtain ⟨c,h⟩ := B.coherent z
  let v : Visit n := (⟨0,z⟩,false)
  let r := meridian (B.graph c) f
  let A := T ^ (r v).power
  let b := label (B.graph c) A.toLinearMap (Motion.shift ∘ f)
  have k (i) : (r i).shift = b i := shift h t v i
  have y : Rule π b := by
    intro i
    rw [← k,← k,show r (π.symm (i,false)) = r (i,false) from meridian_rule h t i]
  obtain ⟨L,l,a,d⟩ := dimension h A y z
  have q : S ⊆ Subgroup.closure (Set.range r) := by
    refine m.trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨x,w,rfl⟩
    exact generated (B.graph c) f x w
  have w : L = ⊤ := by
    apply u.span q L (r v) l
    rintro _ ⟨i,rfl⟩
    exact ⟨powers h t i v,by rw [k,k];exact a i v⟩
  rwa [w,finrank_top] at d

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
