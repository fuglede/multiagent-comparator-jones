import ArborescentTopology.SewnGenerators

/-!
# Cyclic generators and peripheral relations on rational pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

theorem disk_simple : SimplyConnectedSpace Diamond := by
  have := standard.connected
  have k : ConnectedSpace Diamond := (Prod.fst_surjective (β := Angle)).connectedSpace
    continuous_fst
  have := diamond_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Diamond)
  exact simply_connected diamond_extension disk_zero

theorem solid_comm (x : Solid) : IsMulCommutative (FundamentalGroup Solid x) := by
  obtain ⟨d,a⟩ := x
  have := disk_simple
  let m : C(Angle × Angle,Angle) := ⟨fun z => z.1 - a + z.2,by fun_prop⟩
  have e (u v : Route (d,a) (d,a)) : u.trans v = v.trans u := by
    have r : _root_.Path.Homotopic.projRight (u.trans v) =
        _root_.Path.Homotopic.projRight (v.trans u) := by
      unfold _root_.Path.Homotopic.projRight
      rw [map_trans,map_trans]
      exact commute_loops m (fun b => sub_add_cancel b a) (fun b => by simp [m]) _ _
    rw [← _root_.Path.Homotopic.prod_projLeft_projRight (u.trans v),
      ← _root_.Path.Homotopic.prod_projLeft_projRight (v.trans u),r]
    exact congrArg (fun z => _root_.Path.Homotopic.prod z _) (Subsingleton.elim _ _)
  exact ⟨⟨fun p q => congrArg FundamentalGroup.fromPath (e q.toPath p.toPath)⟩⟩

variable {X : Type} [TopologicalSpace X]

theorem solid_injective (e : X ≃ₜ Solid) (x : X) :
    Function.Injective (classOf : FundamentalGroup X x → First X x) := by
  let f := FundamentalGroup.map (⟨_,e.continuous⟩ : C(X,Solid)) x
  have := solid_comm (e x)
  intro p q eq
  apply homeo e x
  exact (Group.Abelianization.lift_apply_of f p).symm.trans
    ((congrArg (Group.Abelianization.lift f) (congrArg Additive.toMul eq)).trans
      (Group.Abelianization.lift_apply_of f q))

variable [CompactSpace X] [T2Space X] {A : Set Ball} {C : TangleCover X A} {v : V}

/-- If the numerator is a unit the transverse loop generates π₁.
The angular loop is the indicated signed power of this generator. -/
theorem solid_generator (e : X ≃ₜ Solid) (s : LocalExtension X)
    (a : Profile C.port v) (i : Bool) (t : V.UnitVal v.p) :
    (∀ p : AtPort C i, ∃ n : ℤ, p = across C i ^ n) ∧
    around C i = across C i ^ (-(v.p * v.q)) := by
  have := C.connected
  obtain ⟨c,h,u⟩ := a.extend (-1 : ℤ)
  let f := evaluate h (C.port (side i start))
  have j := (a.row_injective C.embedding.continuous s h u (C.port (side i start))).comp
    (solid_injective e _)
  have l : f (classOf (across C i)) = v.p := by
    change evaluate h _ (classOf (FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _ _)) = _
    rw [← induced_class C.embedding.continuous,evaluate_induced,horizontal_value _ u]
    simp
  have r : f (classOf (around C i)) = -v.q := by
    change evaluate h _ (classOf (FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _ _)) = _
    rw [← induced_class C.embedding.continuous,evaluate_induced,vertical_value _ u]
    simp
  constructor
  · intro p
    refine ⟨v.p * f (classOf p),j ?_⟩
    change f (classOf p) = f (classOf _)
    rw [class_zpow,map_zsmul,l,zsmul_eq_mul,Int.cast_id]
    rcases t with t|t <;> simp [t]
  apply j
  change f (classOf (around C i)) = f (classOf _)
  rw [class_zpow,map_zsmul,l,r,zsmul_eq_mul,Int.cast_id]
  rcases t with t|t <;> simp [t]

end Jones.Arborescent.Pillow.Geometry.Holonomy
