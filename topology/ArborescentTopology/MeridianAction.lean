import ArborescentTopology.AlexanderModule

/-!
# Deck translation and the conjugation action on the Alexander module
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

open _root_.Path.Homotopic.Quotient

theorem route_trans {y z : X} (f : C(X,Y)) (p : Route x y) (q : Route y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using _root_.Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)

theorem route_symm {y : X} (f : C(X,Y)) (p : Route x y) :
    p.symm.map f = (p.map f).symm := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p => exact congrArg mk (p.map_symm f.continuous).symm

/-- Mathlib multiplies paths in composition order. First following
the meridian and returning along its inverse thus uses m⁻¹ g m. -/
def conjugation (m : FundamentalGroup X x) : IntegralModule X x ≃+ IntegralModule X x :=
  MulEquiv.toAdditive (abelian (MulAut.conjNormal m⁻¹))

theorem conjugation_class (m : FundamentalGroup X x) (g : Derived X x) :
    conjugation m (derivedClass g) = derivedClass (MulAut.conjNormal m⁻¹ g) :=
  congrArg Additive.ofMul (abelian_of _ _)

theorem class_derived (v : IntegralModule X x) : ∃ g : Derived X x, derivedClass g = v := by
  obtain ⟨g,e⟩ := Group.Abelianization.surjective_of _ v.toMul
  exact ⟨g,congrArg Additive.ofMul e⟩

variable {c : Cochain X ℤ}

def returnLoop {z : Sheet c} (h : Closed c) (k : ℤ)
    (γ : Route z (move k z)) (u : FundamentalGroup (Sheet c) z) :
    FundamentalGroup (Sheet c) z :=
  .of (γ.trans ((u.toPath.map ⟨move k,move_continuous h k⟩).trans γ.symm))

theorem projected_return (h : Closed c) (a : Generator h) (z : Sheet c) (k : ℤ)
    (m : FundamentalGroup X z.base) (γ : Route z (move k z))
    (e : γ.map (projection c) = m.toPath) (u : FundamentalGroup (Sheet c) z) :
    fundamental h a z (returnLoop h k γ u) =
      MulAut.conjNormal m⁻¹ (fundamental h a z u) := by
  apply Subtype.ext
  rw [fundamental_value,MulAut.conjNormal_apply,inv_inv,fundamental_value]
  apply_fun FundamentalGroup.toPath
  · change (γ.trans ((u.toPath.map ⟨move k,move_continuous h k⟩).trans γ.symm)).map
      (projection c) = m.toPath.trans ((u.toPath.map (projection c)).trans m.toPath.symm)
    rw [route_trans,route_trans,route_symm,e,← map_comp]
    rfl
  exact fun _ _ t => congrArg FundamentalGroup.fromPath t

theorem return_integral (h : Closed c) (z : Sheet c) (k : ℤ) (γ : Route z (move k z))
    (u : FundamentalGroup (Sheet c) z) (f : H1 (Sheet c)) :
    dual z f (classOf (returnLoop h k γ u)) = dual z (actionOne h k f) (classOf u) := by
  obtain ⟨b,rfl⟩ := represent f
  rw [dual_value,evaluate_class,actionOne,on_class,dual_value,evaluate_class]
  change integral (is_cycle b)
    (γ.trans ((u.toPath.map ⟨move k,move_continuous h k⟩).trans γ.symm)) = _
  rw [integral_trans,integral_trans,integral_symm]
  have e : integral (is_cycle (restrictCycles (move_continuous h k) b)) u.toPath =
      integral (is_cycle b) (u.toPath.map ⟨move k,move_continuous h k⟩) :=
    integral_pull _ _ _ _ rfl
  rw [e]
  abel

variable [CompactSpace X] [T2Space X] [PathConnectedSpace X]

theorem dual_conjugation (p : LocalExtension X) (h : Closed c) (a : Generator h)
    (z : Sheet c) (k : ℤ) (m : FundamentalGroup X z.base)
    (e : evaluate h z.base (classOf m) = k) (f : H1 (Sheet c)) (v : IntegralModule X z.base) :
    dualAlexander p h a z (actionOne h k f) v =
      dualAlexander p h a z f (conjugation m v) := by
  obtain ⟨g,rfl⟩ := class_derived v
  obtain ⟨u,rfl⟩ := (fundamental h a z).surjective g
  rw [evaluate_class] at e
  obtain ⟨γ,t⟩ := lift_route h m.toPath z.label (z.label+k) (by rw [e,add_sub_cancel_left])
  rw [dual_class,conjugation_class,← projected_return h a z k m (.mk γ) t u,
    dual_class,return_integral]

theorem meridian_action (p : LocalExtension X) (h : Closed c) (a : Generator h)
    (z : Sheet c) (m : FundamentalGroup X z.base) (e : evaluate h z.base (classOf m) = 1) :
    ∃ F : H1 (Sheet c) ≃ₗ[ℚ] (IntegralModule X z.base →+ ℚ),
      ∀ f v, F (monodromy h f) v = F f (conjugation m v) :=
  ⟨dualAlexander p h a z,dual_conjugation p h a z 1 m e⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
