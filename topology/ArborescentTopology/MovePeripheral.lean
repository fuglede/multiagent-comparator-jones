import ArborescentTopology.HandCounts

/-!
# Changing basepoints and affine coordinates on peripheral groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch FundamentalGroup
open _root_.Path.Homotopic.Quotient
attribute [local instance] Branched.two_pos

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

theorem carry_path {x y : X} (p : _root_.Path x y) (a : FundamentalGroup X x) :
    (fundamentalGroupMulEquivOfPath p a).toPath =
      (mk p).symm.trans (a.toPath.trans (mk p)) := rfl

theorem carry_natural {x y : X} (f : C(X,Y)) (p : _root_.Path x y) (a : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath (p.map f.continuous) (FundamentalGroup.map f x a) =
      FundamentalGroup.map f y (fundamentalGroupMulEquivOfPath p a) := by
  apply congrArg FundamentalGroup.fromPath
    (a₁ := (fundamentalGroupMulEquivOfPath (p.map f.continuous) (FundamentalGroup.map f x a)).toPath)
    (a₂ := (FundamentalGroup.map f y (fundamentalGroupMulEquivOfPath p a)).toPath)
  change _ = (fundamentalGroupMulEquivOfPath p a).toPath.map f
  rw [carry_path,carry_path,map_trans,map_trans]
  rfl

theorem carry_integral {x y : X} (p : _root_.Path x y) (a : FundamentalGroup X x)
    {c : Cochain X (ℤ × ℤ)} (h : Closed c) :
    evaluate h y (classOf (fundamentalGroupMulEquivOfPath p a)) = evaluate h x (classOf a) := by
  rw [evaluate_class,evaluate_class,carry_path,integral_trans,integral_trans,integral_symm]
  abel

theorem carry_lift (g : M.Marking) (i j : Bool) (p : _root_.Path (lift g (side i start)) (side j start)) :
    let f : C(Torus,Torus) := ⟨_,lift_continuous g⟩
    let r := fundamentalGroupMulEquivOfPath p
    r (FundamentalGroup.map f _ (horizontal i)) =
      horizontal j ^ g.linearPart.a * vertical j ^ g.linearPart.c ∧
    r (FundamentalGroup.map f _ (vertical i)) =
      horizontal j ^ g.linearPart.b * vertical j ^ g.linearPart.d := by
  obtain ⟨c,h,k⟩ := Row.realize ((1,0) : ℤ × ℤ) (0,1)
  let f : C(Torus,Torus) := ⟨_,lift_continuous g⟩
  have v (t : FundamentalGroup Torus (side i start)) :
      evaluate h _ (classOf (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f _ t))) =
        evaluate (h.pullback (lift_continuous g)) _ (classOf t) := by
    rw [carry_integral,evaluate_class,evaluate_class]
    exact (integral_pull _ _ _ f rfl).symm
  unfold f at v
  have a := (basis_injective h k (side j start)).comp (torus_injective _)
  constructor <;> apply a <;> simp only [Function.comp_apply,v,class_mul,class_zpow,
    map_add,map_zsmul,horizontal_value h k,vertical_value h k,horizontal_value _ (k.chart g),
    vertical_value _ (k.chart g)]

theorem port_commute (C : TangleCover X A) (i : Bool) : Commute (across C i) (around C i) := by
  have u : Commute (horizontal i) (vertical i) := by
    apply torus_injective _
    rw [class_mul,class_mul,add_comm]
  exact u.map (portMap C i)

theorem port_change (C : TangleCover X A) (g : M.Marking) (d : g.linearPart.det = 1) (i j : Bool) :
    ∃ e : AtPort (C.marked g d) i ≃* AtPort C j,
      e (across _ i) = across C j ^ g.linearPart.d * around C j ^ (-g.linearPart.c) ∧
      e (around _ i) = across C j ^ (-g.linearPart.b) * around C j ^ g.linearPart.a := by
  have := torus_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Torus)
  let a := undoMark g
  let f : C(Torus,Torus) := ⟨_,lift_continuous a⟩
  let p := PathConnectedSpace.somePath (f (side i start)) (side j start)
  let h := boundaryMap C
  let e := fundamentalGroupMulEquivOfPath (p.map h.continuous)
  have w (u : FundamentalGroup Torus (side i start)) :
      e (portMap (C.marked g d) i u) =
      portMap C j (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f _ u)) := by
    refine Eq.trans ?_ (carry_natural h p (FundamentalGroup.map f _ u))
    apply congrArg e
    have v : u.toPath.map (h.comp f) = (u.toPath.map f).map h := map_comp
    exact congrArg FundamentalGroup.fromPath v
  obtain ⟨l,r⟩ := carry_lift a i j p
  refine ⟨e,(w (horizontal i)).trans ((congrArg (portMap C j) l).trans ?_),
    (w (vertical i)).trans ((congrArg (portMap C j) r).trans ?_)⟩
  · rw [map_mul,map_zpow,map_zpow]
    rfl
  rw [map_mul,map_zpow,map_zpow]
  rfl

end Jones.Arborescent.Pillow.Geometry.Holonomy
