import ArborescentTopology.TorusEquality

/-!
# Detecting and removing torus summands in arbitrary ball charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly Screen

variable {K L M J : Set RoundThree} {i j m n : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

inductive TorusOccurrence : Set RoundThree → Prop
  | here {K : Set RoundThree} (a : TorusKnot K 3 5) : TorusOccurrence K
  | cut {K L M : Set RoundThree} (h : BallSum K L M) (l : TorusOccurrence L) : TorusOccurrence K

theorem TorusOccurrence.ball (a : TorusOccurrence K) : BallOccurrence K := by
  induction a with
  | here h =>
    obtain ⟨e,g⟩ := Weave.Pairs.trans negative_torus (Weave.Pairs.symm h)
    have m : Factor (Three.round '' Signed (-1)) := ⟨-1,.inr rfl,ambient_refl _⟩
    obtain ⟨_,_,P,_⟩ := ten_tiles m
    obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
    obtain ⟨x⟩ := (cover_local P).2.2.nonempty
    have q := d.transport e
    rw [g] at q
    exact .here q j ((factor_group_iff P d j x).mp m).some
  | cut c _ ih => exact .cut c ih

theorem torus_occurs (h : Contains235 K) (k : IsCircle K) : TorusOccurrence K := by
  induction h with
  | here f => exact .here (factor_torus f)
  | cut a b m i _ ih =>
    have t := vertical_ball_sum a b m k
    cases i
    · exact .cut t (ih t.geometric.2.1)
    exact .cut t.symm (ih t.geometric.2.2)

theorem torus_occurrence_iff (P : Presentation K) (k : IsCircle K)
    (t : Trace ρ P.left.raw P.right.raw p) : TorusOccurrence K ↔ 0 < sphericalCount s :=
  ⟨fun h => (ball_occurrence_iff P k t).2.mp h.ball,
    fun h => torus_occurs ((occurs_iff P t).2.mpr h) k⟩

theorem no_torus_bound (P : Presentation K) (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (a : ¬TorusOccurrence K) : 28*(crossings K:ℤ) ≤ 5*curvature P.coefficients :=
  Trimming.no_factor P h u (fun g => a (torus_occurs (contains_of_occurs g) (P.isKnot h)))

inductive TorusRemoval : Set RoundThree → Set RoundThree → ℤ → Prop
  | keep {K J : Set RoundThree} (a : Ambient K J) : TorusRemoval K J 0
  | discard {K J : Set RoundThree} (a : TorusKnot K 3 5) (u : Unknotted J) : TorusRemoval K J 1
  | pair {K L M J U V : Set RoundThree} {i j : ℤ} (h : BallSum K L M) (k : BallSum J U V)
      (l : TorusRemoval L U i) (r : TorusRemoval M V j) : TorusRemoval K J (i+j)

theorem BallRemoval.torus (t : BallRemoval K J i) : TorusRemoval K J i := by
  induction t with
  | keep a => exact .keep a
  | discard a b => exact .discard (factor_torus a) b
  | pair a b _ _ l r => exact .pair a b l r

theorem TorusRemoval.counts (t : TorusRemoval K J i) (h : CoverCounts K n m) :
    0 ≤ i ∧ CoverCounts J (n-i) (m-i) := by
  induction t generalizing n m with
  | keep a => exact ⟨le_rfl,by simpa using h.move a⟩
  | discard a b =>
    obtain ⟨_,_,_,_,_,_,_,x,p,j,_,v⟩ := h
    obtain ⟨e⟩ := torus_surgery p j a
    obtain ⟨rfl,rfl⟩ := v.unique (.single (surgery_group e x).1.some)
    exact ⟨zero_le_one,by simpa using (KnotCounts.empty b).cover⟩
  | pair a b _ _ l r =>
    obtain ⟨_,_,_,_,u,v,e,f⟩ := h.split a
    exact ⟨add_nonneg (l u).1 (r v).1,by convert CoverCounts.add b (l u).2 (r v).2 using 1 <;> omega⟩

theorem KnotCounts.torus_interval (h : KnotCounts K n m) :
    (∃ J, TorusRemoval K J i) ↔ 0 ≤ i ∧ i ≤ m := by
  constructor
  · rintro ⟨_,r⟩
    obtain ⟨a,b⟩ := r.counts h.cover
    have := b.bounds
    omega
  rintro ⟨a,b⟩
  obtain ⟨_,r,_⟩ := h.partial a b
  exact ⟨_,r.torus⟩

theorem torus_stability (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ s, ∃ p : Picture s, Trace ρ P.left.raw P.right.raw p ∧
      s.score.curvature = curvature P.coefficients ∧
      LMO.connected s = (s.score.level:Rat) ∧
      ∃ J, TorusRemoval K J (sphericalCount s) ∧
        Clean K J s (curvature P.coefficients) ∧ ¬ TorusOccurrence J ∧
        ∀ {i L}, TorusRemoval K L i → i ≤ sphericalCount s := by
  obtain ⟨s,p,t,k,e,J,v,q,g⟩ := clean_sum P h u ρ
  have a : KnotCounts K (components s) (sphericalCount s) := ⟨P,ρ,s,p,h,u,t,rfl,rfl⟩
  exact ⟨s,p,t,k,e,J,v.torus,q,fun h => g h.ball,fun r => (a.torus_interval.mp ⟨_,r⟩).2⟩

end Jones.Arborescent.Pillow.Geometry.Direct
