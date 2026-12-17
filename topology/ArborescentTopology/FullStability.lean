import ArborescentTopology.AllSigned

/-!
# Complete removal of signed pretzel factors with both quantitative bounds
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

open Screen

theorem KnotCounts.nonnegative (h : KnotCounts K n m) : 0 ≤ m ∧ m ≤ n := by
  obtain ⟨_,_,s,_,_,_,_,rfl,rfl⟩ := h
  have := spherical_le s
  omega

theorem KnotCounts.criterion (h : KnotCounts K n m) :
    (n = 0 ↔ Unknotted K) ∧ (n = 1 ↔ PresentedPrime K) ∧ (1 < n ↔ PresentedComposite K) := by
  obtain ⟨P,_,_,_,_,_,t,rfl,_⟩ := h
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  obtain ⟨a,b,c,_⟩ := components_criterion P d j w t
  rw [← a,← b,← c]
  omega

theorem KnotCounts.unit (h : KnotCounts K n m) (Q : Presentation K) :
    V.UnitVal (value Q.coefficients) := by
  obtain ⟨P,_,_,_,a,u,_⟩ := h
  exact (unit_isotopic P Q a (ambient_refl _)).mp u

theorem trim_maximal (t : Trim K J i) (h : KnotCounts K n m) :
    i ≤ m ∧ (i = m ↔ ¬ Contains235 J) := by
  have v := trim_counts t h
  have := v.nonnegative
  rw [v.detect]
  omega

structure Clean (K J : Set RoundThree) (s : Forest) (k : ℤ) : Prop where
  cuts : Trim K J (sphericalCount s)
  unchanged : sphericalCount s = 0 → J = K
  counts : KnotCounts J ((components s:ℤ) - sphericalCount s) 0
  exhausted : ¬ Contains235 J
  circle : IsCircle J
  drawing : ∃ Q : Presentation J,
    4*((Q.left.count:ℤ)+Q.right.count) ≤ Trimming.deficit K k s.score.level
  projected : HasProjection J (crossings J)
  crossing : 4*(crossings J:ℤ) ≤ 5*k - 24*(crossings K:ℤ)
  level : 4*(crossings J:ℤ) ≤ 5*(k-48*s.score.level)
  improved : ∀ Q : Presentation J, V.UnitVal (value Q.coefficients) ∧
    28*(crossings J:ℤ) ≤ 5*curvature Q.coefficients
  trivial : Unknotted J ↔ components s = sphericalCount s

theorem complete_stability (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ s, ∃ p : Picture s, Trace ρ P.left.raw P.right.raw p ∧
      s.score.curvature = curvature P.coefficients ∧
      LMO.connected s = (s.score.level:Rat) ∧
      ∃ J, Clean K J s (curvature P.coefficients) := by
  obtain ⟨s,p,t,k,e,_⟩ := reduction_bound P h u ρ ⟨0,0⟩ ⟨0,0⟩
  have a : KnotCounts K (components s) (sphericalCount s) := ⟨P,ρ,s,p,h,u,t,rfl,rfl⟩
  obtain ⟨J,Q,b,f,y⟩ := full_replacement P t
  have H := trim_counts b a
  rw [sub_self] at H
  have r := (trim_maximal b a).2.mp rfl
  have i := b.connected h
  obtain ⟨v,z⟩ := minimum Q
  obtain ⟨c,_,w,_⟩ := p.draw ⟨0,0⟩ ⟨0,0⟩
  obtain ⟨_,_,_,x⟩ := trace_projection P t w
  have l := Stability.remainder s c
  simp only [Stability.Remainder,Stability.Stable] at l
  refine ⟨s,p,t,k,e,J,b,f,H,r,Q.isKnot i,⟨Q,le_min ?_ ?_⟩,v,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro R
    exact ⟨H.unit R,Trimming.no_factor R i (H.unit R) (fun d => r (contains_of_occurs d))⟩
  rw [← H.criterion.1]
  omega

theorem finite_clean (b : ℤ) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K J : Set RoundThree} {s : Forest} {k : ℤ},
        Clean K J s k → Trimming.deficit K k s.score.level ≤ b → ∃ L ∈ S, Ambient J L := by
  obtain ⟨S,f,r⟩ := Listing.finite_closed ((b/4).toNat)
  refine ⟨S,f,?_⟩
  intro K J s k t h
  obtain ⟨Q,q⟩ := t.drawing
  exact r J ⟨t.circle.connected,Q,by omega⟩

end Jones.Arborescent.Pillow.Geometry.Direct
