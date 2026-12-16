import ArborescentTopology.CombineCuts

/-!
# Two deficit bounds and finiteness for the embedded remainder
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Trimming

open Ball SumBall Screen Three Extremal Redraw
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

open Raw.Laurent
open Stability (strip)

variable {K J : Set RoundThree} {ρ : Marks} {d : Presentation} {p : Picture d}

theorem replacement (P : Diagram.Presentation K) (h : Trace ρ P.left.raw P.right.raw p) :
    ∃ (J : Set RoundThree) (Q : Diagram.Presentation J), Trim K J (removed d) ∧
      (removed d = 0 → J = K) ∧
      (Q.left.count:ℤ)+Q.right.count ≤ (strip d).score.cost := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  have e := P.realizes.trans ((numerator_relative l r).symm.transport Three.round)
  by_cases z : removed d = 0
  · obtain ⟨v,i,w,u⟩ := p.draw ⟨0,0⟩ ⟨0,0⟩
    obtain ⟨Q,f,_,_⟩ := trace_projection P h w
    have t := Stability.remainder d v
    refine ⟨K,Q,by rw [z];exact .keep (ambient_refl _),fun _ => rfl,?_⟩
    unfold removed at z
    simp only [Stability.Remainder] at t
    omega
  obtain ⟨J,Q,t,u⟩ := trim h a b e
  exact ⟨J,Q,t,fun m => (z m).elim,u⟩

def deficit (K : Set RoundThree) (k l : ℤ) :=
  min (5*k - 24*(crossings K:ℤ)) (5*(k-48*l))

structure Remainder (K J : Set RoundThree) (d : Presentation) (k : ℤ) : Prop where
  cuts : Trim K J (removed d)
  unchanged : removed d = 0 → J = K
  connected : IsConnected J
  circle : Diagram.IsCircle J
  drawing : ∃ Q : Diagram.Presentation J,
    4*((Q.left.count:ℤ)+Q.right.count) ≤ deficit K k d.score.level
  projected : HasProjection J (crossings J)
  crossing : 4*(crossings J:ℤ) ≤ 5*k - 24*(crossings K:ℤ)
  level : 4*(crossings J:ℤ) ≤ 5*(k-48*d.score.level)

theorem realize (P : Diagram.Presentation K) (a : IsConnected K)
    (h : Trace ρ P.left.raw P.right.raw p) (e : d.score.curvature = curvature P.coefficients) :
    ∃ J, Remainder K J d (curvature P.coefficients) := by
  obtain ⟨u,i,w,c⟩ := p.draw ⟨0,0⟩ ⟨0,0⟩
  obtain ⟨_,_,_,x⟩ := trace_projection P h w
  have t := Stability.remainder d u
  simp only [Stability.Remainder,Stability.Stable] at t
  obtain ⟨J,Q,b,k,y⟩ := replacement P h
  have v := b.connected a
  obtain ⟨r,z⟩ := minimum Q
  refine ⟨J,b,k,v,Q.isKnot v,⟨Q,le_min ?_ ?_⟩,r,?_,?_⟩ <;> omega

theorem stability (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    ∃ d, ∃ p : Picture d, Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
      d.score.curvature = curvature P.coefficients ∧
      LMO.connected d = (d.score.level:Rat) ∧
      ∃ J, Remainder K J d (curvature P.coefficients) := by
  obtain ⟨d,p,t,k,e,_⟩ := reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  exact ⟨d,p,t,k,e,realize P h t k⟩

theorem no_factor (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (a : ¬ Occurs K) :
    28*(crossings K:ℤ) ≤ 5*curvature P.coefficients := by
  obtain ⟨d,_,_,_,_,J,g⟩ := stability P h u
  obtain ⟨l,r⟩ := g.cuts.index
  have f := g.crossing
  rw [g.unchanged (by by_contra x; exact a (r (by omega)))] at f
  omega

theorem finite_remainders (b : ℤ) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K J : Set RoundThree} {d : Presentation} {k : ℤ},
        Remainder K J d k → deficit K k d.score.level ≤ b → ∃ L ∈ S, Ambient J L := by
  obtain ⟨S,f,r⟩ := Listing.finite_closed ((b/4).toNat)
  refine ⟨S,f,?_⟩
  intro K J d k t h
  obtain ⟨Q,q⟩ := t.drawing
  exact r J ⟨t.connected,Q,by omega⟩

end Jones.Arborescent.Pillow.Geometry.Trimming
