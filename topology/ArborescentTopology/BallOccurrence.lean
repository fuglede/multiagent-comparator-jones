import ArborescentTopology.BallPrime

/-!
# Absence of spherical factors in arbitrary iterated sums with collared ball charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

/-- The selected summand need only have a standard cover with group SL(2,5).
Neither the selected summand nor the intermediate cuts require diagrams. -/
inductive BallOccurrence : Set RoundThree → Prop
  | here {K : Set RoundThree} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {p : X → RoundThree} {u : X → X} {x : X} (d : BranchMap p u K) (j : Standard u)
      (e : FundamentalGroup X x ≃* Five.Group5) : BallOccurrence K
  | cut {K L M : Set RoundThree} (c : BallSum K L M) (l : BallOccurrence L) : BallOccurrence K

theorem BallOccurrence.factor (h : Factor K) : BallOccurrence K := by
  obtain ⟨_,_,_,_,_,_,d,j,_,v⟩ := product_single h
  obtain ⟨_,_,P,_⟩ := ten_tiles h
  obtain ⟨x⟩ := (cover_paths P d j).nonempty
  exact .here d j ((factor_group_iff P d j x).mp h).some

theorem BallOccurrence.group (h : BallOccurrence K) (d : BranchMap r τ K)
    (j : Standard τ) (l : LocalExtension W) (w : W) (i : IsCircle K) :
    Reduced.HasFive (FundamentalGroup W w) := by
  induction h generalizing W with
  | here f p e =>
    have := Comparison.path_of_cover d l i.connected.nonempty
    obtain ⟨u⟩ := compare_loops d j f p _ w
    exact Reduced.HasFive.of_iso (u.symm.trans e)
  | cut c _ ih =>
    obtain ⟨⟨X,_,_,_,_,_,p,i,s,x⟩,⟨Y,_,_,_,_,_,q,u,_,y⟩⟩ := c.covers d j l
    obtain ⟨a⟩ := x.nonempty
    obtain ⟨b⟩ := y.nonempty
    obtain ⟨_,⟨J⟩⟩ := ball_product c d j l p i q u a b w
    exact Reduced.HasFive.adjoin J (.inl (ih p i s a c.geometric.2.1))

theorem ball_occurs (h : Contains235 K) (k : IsCircle K) : BallOccurrence K := by
  induction h with
  | here f => exact .factor f
  | cut a b m i _ ih =>
    have t := vertical_ball_sum a b m k
    cases i
    · exact .cut t (ih t.geometric.2.1)
    exact .cut t.symm (ih t.geometric.2.2)

theorem ball_occurrence_iff (P : Presentation K) (i : IsCircle K)
    (t : Trace ρ P.left.raw P.right.raw p) :
    (BallOccurrence K ↔ Contains235 K) ∧ (BallOccurrence K ↔ 0 < sphericalCount s) := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  have a : BallOccurrence K → 0 < sphericalCount s :=
    fun h => (presented_groups P d j w t).five_iff.mp (h.group d j (closure_extension P) w i)
  have f := (occurs_iff P t).2
  exact ⟨⟨f.mpr ∘ a,fun h => ball_occurs h i⟩,a,fun v => ball_occurs (f.mpr v) i⟩

theorem KnotCounts.ball_test (c : KnotCounts K n m) : BallOccurrence K ↔ 0 < m := by
  obtain ⟨P,_,_,_,h,_,t,_,rfl⟩ := c
  exact (ball_occurrence_iff P (P.isKnot h) t).2.trans (by omega)

theorem Clean.no_occurrence {k : ℤ} (h : Clean K J s k) : ¬ BallOccurrence J := by
  rw [h.counts.ball_test]
  omega

theorem clean_sum (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ s, ∃ p : Picture s, Trace ρ P.left.raw P.right.raw p ∧
      s.score.curvature = curvature P.coefficients ∧
      LMO.connected s = (s.score.level:Rat) ∧
      ∃ J, BallRemoval K J (sphericalCount s) ∧
        Clean K J s (curvature P.coefficients) ∧ ¬ BallOccurrence J := by
  obtain ⟨s,p,t,k,e,J,v,q⟩ := ball_stability P h u ρ
  exact ⟨s,p,t,k,e,J,v,q,q.no_occurrence⟩

end Jones.Arborescent.Pillow.Geometry.Direct
