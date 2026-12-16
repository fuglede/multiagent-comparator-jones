import ArborescentTopology.CoverTransport

/-!
# Trivial first group forces the branch set to be a determinant-one knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Raw.Laurent Three Charts Diagram
attribute [local instance] Branched.two_pos

theorem records_vec (d : Diagram) :
    d.raw.vec.q % 2 = d.wires.first ∧ d.raw.vec.p % 2 = d.wires.second := by
  induction d with
  | horizontal | vertical => exact ⟨rfl,rfl⟩
  | tile inv => cases inv <;> exact ⟨rfl,rfl⟩
  | translate _ _ i => exact i
  | turn d i =>
    simp only [raw,Raw.Expr.vec,M.act,M.turn,wires,Int.zero_mul,Int.one_mul,
      Int.neg_one_mul,Int.zero_add,Int.add_zero]
    rw [show ∀ x : ℤ, (-x)%2=x%2 by intro x;omega,i.1,i.2]
    cases d.wires <;> decide
  | sum d e i j =>
    simp only [raw,Raw.Expr.vec,V.sum,wires]
    rw [Int.mul_emod,Int.add_emod,Int.mul_emod d.raw.vec.p,
      Int.mul_emod d.raw.vec.q e.raw.vec.p,i.1,i.2,j.1,j.2]
    cases d.wires <;> cases e.wires <;> decide

theorem odd_pair (d e : Diagram) :
    (d.raw.vec.pair e.raw.vec)%2 = 1 ↔ SingleCycle d e := by
  have i := records_vec d
  have j := records_vec e
  rw [V.pair,Int.add_emod,Int.mul_emod d.raw.vec.q,
    Int.mul_emod d.raw.vec.p,i.1,i.2,j.1,j.2]
  unfold SingleCycle Wiring.single
  cases d.wires <;> cases e.wires <;> decide

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {K : Set RoundThree} {τ : X → X} {r : X → RoundThree}
variable (P : Diagram.Presentation K)

theorem pairing_circle (u : V.UnitVal (P.left.raw.vec.pair P.right.raw.vec)) :
    Diagram.IsCircle K := by
  have t := (odd_pair P.left P.right).mp (by unfold V.UnitVal at u;omega)
  exact (single_circle _ _ t).motion P.realizes.symm

theorem vanishes_iff :
    Vanishes (Branched.closure P).Space ↔ IsCircle K ∧ V.UnitVal (value P.coefficients) := by
  constructor
  · intro j
    have d : V.UnitVal (P.left.raw.vec.pair P.right.raw.vec) := by
      by_contra t
      obtain ⟨_,_,a,b⟩ := pairing_obstruction P t
      exact b (j a)
    have m := pairing_circle P d
    exact ⟨m,(pairing_unit P m.connected).mp d⟩
  rintro ⟨m,t⟩
  exact (unit_iff_vanishes P m.connected).mp t

theorem knot_iff (h : BranchMap r τ K) (a : Standard τ) (x : X) :
    Subsingleton (Group.Abelianization (FundamentalGroup X x)) ↔
      IsCircle K ∧ V.UnitVal (value P.coefficients) := by
  constructor
  · intro m
    obtain ⟨e⟩ := Comparison.presented P h a (Screen.ambient_refl _)
    obtain ⟨_,u,v⟩ := cover_local P
    have := e.symm.locallyPathConnectedSpace
    have := e.symm.pathConnectedSpace
    have t : Subsingleton (First X x) :=
      ⟨fun y z => congrArg Additive.ofMul (m.elim y.toMul z.toMul)⟩
    exact (vanishes_iff P).mp (Vanishes.transfer (of_trivial_first x t) e)
  rintro ⟨k,t⟩
  exact (standard_unit_iff P k.connected h a x).mp t

theorem sphere_knot (e : (Branched.closure P).Space ≃ₜ RoundThree) :
    IsCircle K ∧ V.UnitVal (value P.coefficients) :=
  (vanishes_iff P).mp (Vanishes.transfer (fun t => Comparison.round_exact t) e.symm)

theorem unknot_unit (h : Unknotted K) : V.UnitVal (value P.coefficients) := by
  obtain ⟨_,_,_,j,_,a⟩ := standard_cover P
  obtain ⟨e⟩ := Comparison.sphere_of_unknot j a h
  exact (sphere_knot P e).2

end Jones.Arborescent.Pillow.Geometry.Periods
