import ArborescentTopology.ContractLift

/-!
# The rational dual of the abelianized fundamental group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev DualFirst (X : Type) [TopologicalSpace X] (x : X) := First X x →+ ℚ

theorem eval_sub (x : X) (a b : Cycles X) :
    evaluate (is_cycle (a-b)) x = evaluate (is_cycle a) x - evaluate (is_cycle b) x := by
  apply AddMonoidHom.ext
  intro u
  obtain ⟨p,rfl⟩ := class_onto x u
  rw [AddMonoidHom.sub_apply,evaluate_class,evaluate_class,evaluate_class]
  exact integral_sub _ _ _

def dualMap (x : X) : Cycles X →ₗ[ℚ] DualFirst X x where
  toFun a := evaluate (is_cycle a) x
  map_add' a b := by
    have t := eval_sub x (a+b) b
    rw [add_sub_cancel_right] at t
    exact (sub_eq_iff_eq_add.mp t.symm)
  map_smul' r a := by
    apply AddMonoidHom.ext
    intro u
    exact DFunLike.congr_fun (evaluate_map (is_cycle a)
      (LinearMap.lsmul ℚ ℚ r).toAddMonoidHom x) u

def dual (x : X) : H1 X →ₗ[ℚ] DualFirst X x := (boundaries X).liftQ (dualMap x) (by
  intro a t
  apply LinearMap.mem_ker.mpr
  apply AddMonoidHom.ext
  intro u
  obtain ⟨p,rfl⟩ := class_onto x u
  exact (evaluate_class (is_cycle a) p).trans (Exact.vanish t _ _))

theorem dual_value (x : X) (a : Cycles X) : dual x (cls a) = evaluate (is_cycle a) x := rfl

theorem dual_natural {f : X → Y} (k : Continuous f) (x : X) (a : H1 Y) (u : First X x) :
    dual x (onOne k a) u = dual (f x) a (induced k x u) := by
  obtain ⟨b,rfl⟩ := represent a
  exact (evaluate_induced k (is_cycle b) x u).symm

theorem dual_bijective [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (s : Periods.Small X) (x : X) : Function.Bijective (dual x) := by
  constructor
  · intro u v
    obtain ⟨a,rfl⟩ := represent u
    obtain ⟨b,rfl⟩ := represent v
    exact fun e => (cls_eq a b).mpr ((same_evaluation (is_cycle a) (is_cycle b) x).mpr e)
  intro f
  obtain ⟨c,h,t⟩ := s.all_evaluations x f
  exact ⟨cls ⟨c,h⟩,t⟩

variable [CompactSpace X] [T2Space X] [PathConnectedSpace X]
variable {c : Cochain X ℤ}

theorem dual_cover (p : LocalExtension X) (h : Closed c) (a : Generator h) (z : Sheet c) :
    Function.Bijective (dual z) := by
  have t := sheet_contracts p h
  have := t.local_paths
  have := Generator.connected h a
  obtain ⟨s⟩ := t.small_loops
  exact dual_bijective s z

def identification (p : LocalExtension X) (h : Closed c) (a : Generator h) (z : Sheet c) :
    H1 (Sheet c) ≃ₗ[ℚ] DualFirst (Sheet c) z :=
  LinearEquiv.ofBijective _ (dual_cover p h a z)

theorem deck_dual (p : LocalExtension X) (h : Closed c) (a : Generator h)
    (z : Sheet c) (k : ℤ) (f : H1 (Sheet c)) (u : First (Sheet c) z) :
    identification p h a z (actionOne h k f) u =
      identification p h a (move k z) f (induced (move_continuous h k) z u) :=
  dual_natural _ _ _ _

end Jones.Arborescent.Pillow.Geometry.Alexander
