import ArborescentTopology.DualArrows

/-!
# Taking face differences before the local orientations agree
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

namespace PlanarData

variable (B : PlanarData π R)

def adjust {M : Type} [Neg M] (b : Bool) (x : M) := if b then -x else x

def gradient : (R → ℚ) →ₗ[ℚ] (Visit n → ℚ) where
  toFun f v := f (B.arm v true).2 - f (B.arm v true).1
  map_add' f g := by ext v;simp only [Pi.add_apply];ring
  map_smul' c f := by ext v;simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]

def incoming (x : Visit n → ℚ) (v : Visit n) :=
  adjust (B.twist (π.symm v)) (x (π.symm v))

def boundary : (Visit n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x i := x (i,false) + x (i,true) - (B.incoming x (i,false) + B.incoming x (i,true))
  map_add' x y := by
    ext i
    simp only [incoming,adjust,Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    simp only [incoming,adjust,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

theorem incoming_gradient (f : R → ℚ) (v) :
    B.incoming (B.gradient f) v = f (B.arm v false).2 - f (B.arm v false).1 := by
  obtain ⟨u,rfl⟩ := π.surjective v
  rw [incoming,π.symm_apply_apply,B.align]
  change adjust (B.twist u) (f _ - f _) = _
  cases B.twist u <;> simp [reverse,adjust]

theorem exact_le : LinearMap.range B.gradient ≤ LinearMap.ker B.boundary := by
  rintro _ ⟨f,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext i
  change B.gradient f (i,false) + B.gradient f (i,true) -
    (B.incoming _ _ + B.incoming _ _) = 0
  rw [B.incoming_gradient,B.incoming_gradient]
  simp only [gradient,LinearMap.coe_mk,AddHom.coe_mk,arm,ite_false,ite_true,Bool.false_eq_true]
  ring

theorem gradient_rank : n+1 ≤ finrank ℚ (LinearMap.range B.gradient) := by
  obtain ⟨⟨x⟩,a⟩ := B.regions
  let := Fintype.ofFinite R
  let f : LinearMap.ker B.gradient →ₗ[ℚ] ℚ :=
    (LinearMap.proj x).comp (LinearMap.ker B.gradient).subtype
  have t (r : LinearMap.ker B.gradient) (u : R) : r.val u = f r := by
    apply B.constant r.val _ u x
    intro v
    exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp r.prop) v)).symm
  have j : Function.Injective f := by
    intro r s h
    exact Subtype.ext (funext fun u => (t r u).trans (h.trans (t s u).symm))
  have b := LinearMap.finrank_le_finrank_of_injective j
  have l := B.gradient.finrank_range_add_finrank_ker
  rw [finrank_self] at b
  rw [finrank_pi,← Nat.card_eq_fintype_card,B.euler] at l
  omega

theorem lower : n + 1 ≤ finrank ℚ (LinearMap.ker B.boundary) :=
  B.gradient_rank.trans (Submodule.finrank_mono B.exact_le)

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
