import ArborescentTopology.DualPeriods

/-!
# The abelianized commutator subgroup and the first group of the cyclic cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X : Type} [TopologicalSpace X] {c : Cochain X ℤ}

abbrev Derived (X : Type) [TopologicalSpace X] (x : X) :=
  ↥(commutator (FundamentalGroup X x))

/-- The integral Alexander module as an additive group. The action
of a meridian is induced by conjugation on the commutator subgroup. -/
abbrev IntegralModule (X : Type) [TopologicalSpace X] (x : X) :=
  Additive (Group.Abelianization (Derived X x))

def derivedClass {x : X} (g : Derived X x) : IntegralModule X x :=
  .ofMul (Group.Abelianization.of g)

theorem projection_injective (h : Closed c) (z : Sheet c) :
    Function.Injective (FundamentalGroup.map (projection c) z) := by
  intro u v e
  have t : u.toPath = v.toPath :=
    (Sheet.cover h).injective_path_homotopic_map z z (congrArg FundamentalGroup.toPath e)
  exact congrArg FundamentalGroup.fromPath t

def fundamental (h : Closed c) (a : Generator h) (z : Sheet c) :
    FundamentalGroup (Sheet c) z ≃* Derived X z.base :=
  (MulEquiv.ofBijective (FundamentalGroup.map (projection c) z).rangeRestrict
    ⟨fun _ _ e => projection_injective h z (congrArg Subtype.val e),
      MonoidHom.rangeRestrict_surjective _⟩).trans
    (MulEquiv.subgroupCongr (Generator.image h a z))

theorem fundamental_value (h : Closed c) (a : Generator h) (z : Sheet c)
    (u : FundamentalGroup (Sheet c) z) :
    (fundamental h a z u).val = FundamentalGroup.map (projection c) z u := rfl

section Abelian
variable {G H : Type} [Group G] [Group H]

open Group.Abelianization

def abelian (e : G ≃* H) : Group.Abelianization G ≃* Group.Abelianization H where
  __ := Group.Abelianization.map e.toMonoidHom
  invFun := Group.Abelianization.map e.symm.toMonoidHom
  left_inv x := by
    obtain ⟨x,rfl⟩ := surjective_of _ x
    change Group.Abelianization.map _ (Group.Abelianization.map _ (of x)) = _
    rw [map_of,map_of]
    exact congrArg of (e.symm_apply_apply _)
  right_inv y := by
    obtain ⟨y,rfl⟩ := surjective_of _ y
    change Group.Abelianization.map _ (Group.Abelianization.map _ (of y)) = _
    rw [map_of,map_of]
    exact congrArg of (e.apply_symm_apply _)

theorem abelian_of (e : G ≃* H) (g : G) : abelian e (of g) = of (e g) :=
  map_of e.toMonoidHom g

end Abelian

def moduleEquiv (h : Closed c) (a : Generator h) (z : Sheet c) :
    First (Sheet c) z ≃+ IntegralModule X z.base :=
  MulEquiv.toAdditive (abelian (fundamental h a z))

theorem module_class (h : Closed c) (a : Generator h) (z : Sheet c)
    (u : FundamentalGroup (Sheet c) z) :
    moduleEquiv h a z (classOf u) = derivedClass (fundamental h a z u) :=
  congrArg Additive.ofMul (abelian_of _ _)

def precompose {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    (A →+ ℚ) ≃ₗ[ℚ] (B →+ ℚ) where
  toFun f := f.comp e.symm.toAddMonoidHom
  invFun g := g.comp e.toAddMonoidHom
  left_inv f := AddMonoidHom.ext fun x => congrArg f (e.symm_apply_apply x)
  right_inv g := AddMonoidHom.ext fun y => congrArg g (e.apply_symm_apply y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CompactSpace X] [T2Space X] [PathConnectedSpace X]

def dualAlexander (p : LocalExtension X) (h : Closed c) (a : Generator h) (z : Sheet c) :
    H1 (Sheet c) ≃ₗ[ℚ] (IntegralModule X z.base →+ ℚ) :=
  (identification p h a z).trans (precompose (moduleEquiv h a z))

theorem dual_class (p : LocalExtension X) (h : Closed c) (a : Generator h) (z : Sheet c)
    (f : H1 (Sheet c)) (u : FundamentalGroup (Sheet c) z) :
    dualAlexander p h a z f (derivedClass (fundamental h a z u)) = dual z f (classOf u) := by
  rw [← module_class]
  exact congrArg (dual z f) ((moduleEquiv h a z).symm_apply_apply _)

end Jones.Arborescent.Pillow.Geometry.Alexander
