import ArborescentTopology.IncompressibleSeam

/-!
# The two winding numbers distinguish every based homotopy class on a torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {x : X}

theorem maps_id (p : Route x x) : p.map (ContinuousMap.id X) = p := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem commute_loops (m : C(X × X,X)) (l : ∀ a, m (a,x) = a) (r : ∀ a, m (x,a) = a)
    (u v : Route x x) : u.trans v = v.trans u := by
  let i : C(X,X × X) := ⟨fun a => (a,x),by fun_prop⟩
  let j : C(X,X × X) := ⟨fun a => (x,a),by fun_prop⟩
  have a : u.map i = _root_.Path.Homotopic.prod u (.refl x) := by
    induction u using _root_.Path.Homotopic.Quotient.ind with
    | mk p => rfl
  have b : v.map j = _root_.Path.Homotopic.prod (.refl x) v := by
    induction v using _root_.Path.Homotopic.Quotient.ind with
    | mk p => rfl
  have h : (u.map i).trans (v.map j) = (v.map j).trans (u.map i) := by
    rw [a,b,_root_.Path.Homotopic.comp_prod_eq_prod_comp,
      _root_.Path.Homotopic.comp_prod_eq_prod_comp,trans_refl,refl_trans,refl_trans,trans_refl]
  have e : (u.trans v).map (m.comp i) = (v.trans u).map (m.comp i) := by
    have d : m.comp i = m.comp j := ContinuousMap.ext fun t => (l t).trans (r t).symm
    have y : ∀ f g : C(X,X), f = g → HEq (v.map f) (v.map g) := by rintro f _ rfl; rfl
    rw [map_trans,map_trans,show v.map (m.comp i) = v.map (m.comp j) from eq_of_heq (y _ _ d),
      map_comp,map_comp,← map_trans,h,map_trans]
  rw [show m.comp i = ContinuousMap.id X from ContinuousMap.ext l,maps_id,maps_id] at e
  exact e

theorem torus_comm (x : Torus) : IsMulCommutative (FundamentalGroup Torus x) := by
  let m : C(Torus × Torus,Torus) := ⟨fun z => z.1 - x + z.2,by fun_prop⟩
  refine ⟨⟨fun p q => ?_⟩⟩
  exact congrArg FundamentalGroup.fromPath
    (commute_loops m (fun a => sub_add_cancel a x) (fun a => by simp [m]) q.toPath p.toPath)

theorem torus_injective (x : Torus) :
    Function.Injective (classOf : FundamentalGroup Torus x → First Torus x) := by
  have := torus_comm x
  intro p q e
  let f := MonoidHom.id (FundamentalGroup Torus x)
  exact (Group.Abelianization.lift_apply_of f p).symm.trans
    ((congrArg (Group.Abelianization.lift f) (congrArg Additive.toMul e)).trans
      (Group.Abelianization.lift_apply_of f q))

theorem belt_injective (b : Bool) : Injects (belt_embedding b).continuous := by
  have := Branched.two_pos
  let i : C(Tube,Torus) := ⟨_,(belt_embedding b).continuous⟩
  obtain ⟨f,u⟩ := ContinuousMap.exists_extension
    ((belt_embedding b).continuous.isClosedEmbedding (belt_embedding b).injective)
    (⟨fun z => z.1.val,by fun_prop⟩ : C(Tube,ℝ))
  let r : C(Torus,Tube) := ⟨fun z => (Set.projIcc 0 1 zero_le_one (f z),z.2),
    (continuous_projIcc.comp f.continuous).prodMk continuous_snd⟩
  have a : r.comp i = ContinuousMap.id Tube :=
    ContinuousMap.ext fun z => Prod.ext
      ((congrArg (Set.projIcc 0 1 zero_le_one) (DFunLike.congr_fun u z)).trans
      (Set.projIcc_val _ z.1)) rfl
  intro o p q h
  have e : p.toPath.map i = q.toPath.map i := congrArg FundamentalGroup.toPath h
  have t : p.toPath.map (r.comp i) = q.toPath.map (r.comp i) := by
    rw [map_comp,map_comp,e]
  rw [a,maps_id,maps_id] at t
  exact congrArg FundamentalGroup.fromPath t

theorem class_mul (p q : FundamentalGroup X x) :
    classOf (p*q) = classOf p + classOf q :=
  congrArg Additive.ofMul (map_mul Group.Abelianization.of p q)

theorem class_zpow (p : FundamentalGroup X x) (k : ℤ) :
    classOf (p^k) = k • classOf p :=
  congrArg Additive.ofMul (map_zpow Group.Abelianization.of p k)

theorem class_one : classOf (1 : FundamentalGroup X x) = 0 :=
  congrArg Additive.ofMul (map_one Group.Abelianization.of)

end Jones.Arborescent.Pillow.Geometry.Holonomy
