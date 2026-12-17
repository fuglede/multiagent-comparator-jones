import ArborescentTopology.AlexanderSplice

/-!
# An intrinsic order polynomial of a group with infinite cyclic abelianization
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

abbrev Abel (G : Type) [Group G] := Additive (Group.Abelianization G)
abbrev AlexanderModule (G : Type) [Group G] := Abel (commutator G)

variable {G H : Type} [Group G] [Group H]

def abelClass (m : G) : Abel G := .ofMul (Group.Abelianization.of m)

/-- Either generator of the abelianization is allowed, and any lift
of the generator to the group. -/
def Meridian (m : G) := ∃ e : Abel G ≃+ ℤ, e (abelClass m) = 1

def actBy (m : G) : AlexanderModule G ≃+ AlexanderModule G :=
  MulEquiv.toAdditive (abelian (MulAut.conjNormal m⁻¹))

/-- The order on the rational dual of the abelianized commutator,
computed with any meridional lift. -/
structure HasOrder (G : Type) [Group G] (p : ℚ[X]) : Prop where
  generator : ∃ m : G, Meridian m
  finite : Module.Finite ℚ (AlexanderModule G →+ ℚ)
  value : let _ := finite
          ∀ m : G, Meridian m → (operator _ (actBy m)).charpoly = p

theorem Meridian.map {m : G} (h : Meridian m) (e : G ≃* H) : Meridian (e m) := by
  obtain ⟨f,t⟩ := h
  let a := MulEquiv.toAdditive (abelian e)
  have k : a (abelClass m) = abelClass (e m) := congrArg Additive.ofMul (abelian_of e m)
  exact ⟨a.symm.trans f,by rw [← k,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,t]⟩

theorem Meridian.unit {m : G} (h : Meridian m) (e : Abel G ≃+ ℤ) :
    V.UnitVal (e (abelClass m)) := by
  obtain ⟨f,r⟩ := h
  have t := unit_value (f.symm.trans e).toAddMonoidHom (f.symm.trans e).surjective
  change V.UnitVal (e (f.symm 1)) at t
  rwa [← r,AddEquiv.symm_apply_apply] at t

def derivedEquiv (e : G ≃* H) : commutator G ≃* commutator H :=
  (e.subgroupMap (commutator G)).trans (MulEquiv.subgroupCongr (by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective];rfl))

theorem derived_value (e : G ≃* H) (g : commutator G) :
    (derivedEquiv e g).val = e g.val := rfl

def moduleMap (e : G ≃* H) : AlexanderModule G ≃+ AlexanderModule H :=
  MulEquiv.toAdditive (abelian (derivedEquiv e))

theorem module_class_map (e : G ≃* H) (g : commutator G) :
    moduleMap e (abelClass g) = abelClass (derivedEquiv e g) :=
  congrArg Additive.ofMul (abelian_of _ _)

theorem action_class (m : G) (g : commutator G) :
    actBy m (abelClass g) = abelClass (MulAut.conjNormal m⁻¹ g) :=
  congrArg Additive.ofMul (abelian_of _ _)

theorem module_commutes (e : G ≃* H) (m : G) (a : AlexanderModule G) :
    moduleMap e (actBy m a) = actBy (e m) (moduleMap e a) := by
  obtain ⟨g,b⟩ := Group.Abelianization.surjective_of _ a.toMul
  rw [← show abelClass g = a from congrArg Additive.ofMul b,action_class,
    module_class_map,module_class_map,action_class]
  apply congrArg abelClass
  apply Subtype.ext
  rw [derived_value,MulAut.conjNormal_apply,MulAut.conjNormal_apply,derived_value,
    map_mul,map_mul,map_inv,map_inv,map_inv]

theorem dual_commutes (e : G ≃* H) (m : G) (v : AlexanderModule G →+ ℚ) :
    precompose (moduleMap e) (operator _ (actBy m) v) =
      operator _ (actBy (e m)) (precompose (moduleMap e) v) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := (moduleMap e).surjective x
  change v (actBy m ((moduleMap e).symm (moduleMap e a))) =
    v ((moduleMap e).symm (actBy (e m) (moduleMap e a)))
  rw [← module_commutes,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

variable {p q : ℚ[X]}

theorem HasOrder.map (h : HasOrder G p) (e : G ≃* H) : HasOrder H p := by
  obtain ⟨m,u⟩ := h.generator
  have := h.finite
  have k := Module.Finite.equiv (precompose (moduleMap e))
  refine ⟨⟨_,u.map e⟩,k,?_⟩
  intro _ z a
  obtain ⟨g,rfl⟩ := e.surjective z
  have b : Meridian g := by simpa using a.map e.symm
  exact (intertwines _ _ _ (dual_commutes e g)).symm.trans (h.value g b)

theorem HasOrder.unique (h : HasOrder G p) (k : HasOrder G q) : p = q := by
  obtain ⟨m,u⟩ := h.generator
  exact (h.value m u).symm.trans (k.value m u)

end Jones.Arborescent.Pillow.Geometry.Alexander
