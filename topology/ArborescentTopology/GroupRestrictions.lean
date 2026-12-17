import ArborescentTopology.FillingMaps

/-!
# Obstructions to embedding a cover group in a free product of finite groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Reduced Periods Patch
attribute [local instance] Branched.two_pos

def RestrictedLoops (X : Type) [TopologicalSpace X] :=
  ∀ x : X, Restrictions (FundamentalGroup X x)

variable {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y]

theorem restricted_point [PathConnectedSpace X] {x : X} (h : Restrictions (FundamentalGroup X x)) :
    RestrictedLoops X := by
  intro y
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  exact h.sub e.toMonoidHom e.injective

theorem RestrictedLoops.move (h : RestrictedLoops X) (e : Y ≃ₜ X) : RestrictedLoops Y :=
  fun y => (h (e y)).sub (FundamentalGroup.map ⟨_,e.continuous⟩ _) (homeo e y)

theorem no_lattice : ¬ Restrictions (Multiplicative (ℤ × ℤ)) := by
  intro t
  let x : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1,0)
  let y : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0,1)
  obtain ⟨m,n,q,e⟩ := t.rank x y (mul_comm _ _)
  have f : m • ((1,0) : ℤ × ℤ) = n • ((0,1) : ℤ × ℤ) := congrArg Multiplicative.toAdd e
  simp at f
  omega

theorem RestrictedLoops.no_torus (h : RestrictedLoops X) (t : IncompressibleTorus X) : False := by
  obtain ⟨f,e,k⟩ := t
  obtain ⟨m⟩ := lattice 0
  have a := (h (f (wrap 0))).sub (FundamentalGroup.map ⟨_,e.continuous⟩ _) (k (wrap 0))
  exact no_lattice (a.sub m.symm.toMonoidHom m.symm.injective)

theorem power_finite {a c : G} {m n : ℤ} (hm : m ≠ 0) (t : a^m = c^n)
    (u : IsOfFinOrder c) : IsOfFinOrder a := by
  have v : IsOfFinOrder (a^m) := by rw [t];exact u.zpow
  obtain ⟨k,w,e⟩ := isOfFinOrder_iff_zpow_eq_one.mp v
  exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨m*k,mul_ne_zero hm w,by rw [zpow_mul,e]⟩

theorem restricted_triangle {a b c : G} {i j k l m n : ℤ}
    (h : Restrictions G) (u : Commute c a) (v : Commute c b)
    (p : i ≠ 0) (q : j ≠ 0) (r : k ≠ 0)
    (d : a^i = c^l) (e : b^j = c^m) (f : (b*a)⁻¹ ^ k = c^n) :
    IsOfFinOrder (a*b*(b*a)⁻¹) := by
  by_cases t : IsOfFinOrder c
  · have s := (power_finite r f t).inv
    rw [inv_inv] at s
    have y := (finite_conj (MulAut.conj a).toMonoidHom (MulAut.conj a).injective _).mpr s
    change IsOfFinOrder (MulAut.conj a (b*a)) at y
    rw [MulAut.conj_apply,← mul_assoc,mul_inv_cancel_right] at y
    exact h.torsion a b (power_finite p d t) (power_finite q e t) y
  rw [(h.central c a b t u v).eq,mul_inv_cancel]
  exact IsOfFinOrder.one

theorem solid_powers {A : Set Ball} {C : TangleCover Solid A} {v : V}
    (a : Profile C.port v) (i : Bool) :
    Commute (around C i) (across C i) ∧ across C i ^ v.q = around C i ^ (-v.p) := by
  have := C.connected
  obtain ⟨c,h,u⟩ := a.extend (-1 : ℤ)
  let f := evaluate h (C.port (side i start))
  have j := (a.row_injective C.embedding.continuous solid_extension h u
    (C.port (side i start))).comp (solid_injective (Homeomorph.refl _) _)
  have l : f (classOf (across C i)) = v.p := by
    change evaluate h _ (classOf (FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _ _)) = _
    rw [← induced_class C.embedding.continuous,evaluate_induced,horizontal_value _ u]
    simp
  have r : f (classOf (around C i)) = -v.q := by
    change evaluate h _ (classOf (FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _ _)) = _
    rw [← induced_class C.embedding.continuous,evaluate_induced,vertical_value _ u]
    simp
  refine ⟨isMulCommutative_iff.mp (solid_comm _) _ _,j ?_⟩
  change f (classOf _) = f (classOf _)
  rw [class_zpow,map_zsmul,class_zpow,map_zsmul,l,r,zsmul_eq_mul,zsmul_eq_mul]
  simp [mul_comm]

end Jones.Arborescent.Pillow.Geometry.Holonomy
