import ArborescentTopology.ProductPerfect

/-!
# The numbers of all nonempty components and of signed pretzel components on embedded knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly
open Trimming (Trim Cut)

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ}
    {ρ : Marks} {s : Forest} {p : Picture s}

def KnotCounts (K : Set RoundThree) (n m : ℤ) :=
  ∃ (P : Presentation K) (ρ : Marks) (s : Forest) (p : Picture s),
    IsConnected K ∧ V.UnitVal (value P.coefficients) ∧ Trace ρ P.left.raw P.right.raw p ∧
    n = components s ∧ m = sphericalCount s

theorem knot_counts (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) : ∃ n m, KnotCounts K n m := by
  obtain ⟨s,p,t,_⟩ := Screen.reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  exact ⟨_,_,P,_,s,p,h,u,t,rfl,rfl⟩

theorem KnotCounts.unique (a : KnotCounts K n m) (b : KnotCounts K n' m') :
    n = n' ∧ m = m' := by
  obtain ⟨P,_,_,_,_,_,u,rfl,rfl⟩ := a
  obtain ⟨Q,_,_,_,_,_,v,rfl,rfl⟩ := b
  obtain ⟨l,r⟩ := counts_invariant P Q (Screen.ambient_refl _) u v
  exact ⟨congrArg Int.ofNat l,congrArg Int.ofNat r⟩

theorem KnotCounts.move (a : KnotCounts K n m) (f : Ambient K L) : KnotCounts L n m := by
  obtain ⟨P,ρ,s,p,i,u,t,rfl,rfl⟩ := a
  exact ⟨⟨P.left,P.right,f.symm.trans P.realizes⟩,ρ,s,p,(Trimming.connected f).mp i,u,t,rfl,rfl⟩

theorem KnotCounts.detect (a : KnotCounts K n m) : Contains235 K ↔ 0 < m := by
  obtain ⟨P,_,_,_,_,_,t,_,rfl⟩ := a
  exact (occurs_iff P t).2.trans (by omega)

theorem KnotCounts.empty (a : Unknotted K) : KnotCounts K 0 0 := by
  let P : Presentation K := ⟨.horizontal,.vertical,a.trans Trimming.empty.symm⟩
  have t : Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw Picture.empty :=
    .base (by trivial) (by trivial) (by exact Or.inr rfl)
  obtain ⟨h,u,_⟩ := (zero_curvature_iff P).mpr a
  have e : sphericalCount .empty = 0 := by
    have : IsEmpty (Spherical .empty) := ⟨fun i => Empty.elim i.val⟩
    exact Nat.card_eq_zero.mpr (.inl this)
  exact ⟨P,_,_,_,h,u,t,rfl,by rw [e];rfl⟩

theorem KnotCounts.single (a : Extremal.Factor K) : KnotCounts K 1 1 := by
  obtain ⟨h,_,P,_,u,_⟩ := ten_tiles a
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  obtain ⟨e⟩ := (factor_group_iff P d j x).mp a
  obtain ⟨s,p,t,_⟩ := Screen.reduction_bound P h.connected u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have l := presented_groups P d j x t
  have k := l.five_iff.mp (Reduced.HasFive.of_iso e)
  have f : FixedLoops (Branched.closure P).Space := by
    have := (cover_local P).2.2
    have : Finite (FundamentalGroup (Branched.closure P).Space x) := Finite.of_injective _ e.injective
    exact fixed_at (x := x) (Reduced.finite_fixed _)
  have w := (components_criterion P d j x t).2.2.2.1.mpr f
  have := finite_components s
  have m : sphericalCount s ≤ components s := by
    rw [← card_components]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact ⟨P,_,_,_,h.connected,u,t,by omega,by omega⟩

end Jones.Arborescent.Pillow.Geometry.Direct
