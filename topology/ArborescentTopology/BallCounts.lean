import ArborescentTopology.CoverCounts

/-!
# Sharp upper bound on the number of signed factors removed in arbitrary ball charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Graph (SphereFactors SphereSum)
open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

open Reduced (GroupCounts HasFive FiveIndex)

theorem CoverCounts.add (h : BallSum K L M) (a : CoverCounts L n m) (b : CoverCounts M n' m') :
    CoverCounts K (n+n') (m+m') := by
  obtain ⟨_,_,_,_,_,_,d,j,l,c⟩ := Comparison.rejoin h a.admit b.admit
  obtain ⟨w⟩ := c.nonempty
  obtain ⟨_,_,_,_,_,_,_,x,p,i,t,f⟩ := a
  obtain ⟨_,_,_,_,_,_,_,y,q,k,u,g⟩ := b
  obtain ⟨_,⟨J⟩⟩ := ball_product h d j l p i q k x y w
  exact ⟨h.1,_,_,inferInstance,inferInstance,_,_,w,d,j,J.perfect.mpr ⟨t,u⟩,.add J f g⟩

theorem CoverCounts.split (a : CoverCounts K n m) (h : BallSum K L M) :
    ∃ i j k l, CoverCounts L i j ∧ CoverCounts M k l ∧ n = i+k ∧ m = j+l := by
  obtain ⟨_,_,_,_,_,_,_,w,d,j,t,c⟩ := a
  obtain ⟨_,v,u⟩ := h.geometric
  obtain ⟨⟨_,_,_,_,_,_,p,i,_,s⟩,⟨_,_,_,_,_,_,q,k,_,r⟩⟩ := h.covers d j (j.extension d)
  obtain ⟨x⟩ := s.nonempty
  obtain ⟨y⟩ := r.nonempty
  obtain ⟨_,⟨J⟩⟩ := ball_product h d j (j.extension d) p i q k x y w
  obtain ⟨f,g⟩ := J.perfect.mp t
  obtain ⟨_,_,_,_,l,r,b⟩ := c.split J
  exact ⟨_,_,_,_,⟨v,_,_,inferInstance,inferInstance,_,_,x,p,i,f,l⟩,
    ⟨u,_,_,inferInstance,inferInstance,_,_,y,q,k,g,r⟩,b⟩

theorem CoverCounts.occurrence (a : CoverCounts K n m) (h : BallOccurrence K) : 0 < m := by
  obtain ⟨u,_,_,_,_,_,_,x,p,i,_,c⟩ := a
  exact c.detect.mp (h.group p i (i.extension p) x u)

theorem BallRemoval.counts (t : BallRemoval K J i) (h : CoverCounts K n m) :
    CoverCounts J (n-i) (m-i) := by
  induction t generalizing n m with
  | keep a => simpa using h.move a
  | discard a b =>
    obtain ⟨rfl,rfl⟩ := h.unique (KnotCounts.single a).cover
    simpa using (KnotCounts.empty b).cover
  | pair a b _ _ l r =>
    obtain ⟨_,_,_,_,u,v,e,f⟩ := h.split a
    convert CoverCounts.add b (l u) (r v) using 1 <;> omega

theorem BallRemoval.bound (t : BallRemoval K J i) (h : CoverCounts K n m) :
    0 ≤ i ∧ i ≤ m ∧ (BallOccurrence J → i < m) := by
  have v := t.counts h
  have := v.bounds
  have a : 0 ≤ i := by
    clear h v this
    induction t with
    | keep => exact le_rfl
    | discard => exact zero_le_one
    | pair _ _ _ _ u w => exact add_nonneg u w
  exact ⟨a,by omega,fun c => by have := v.occurrence c;omega⟩

theorem BallRemoval.maximal (t : BallRemoval K J i) (h : CoverCounts K n m) (Q : Presentation J) :
    i = m ↔ ¬ BallOccurrence J := by
  have v := (t.counts h).presented Q
  rw [v.ball_test]
  have := t.bound h
  omega

theorem removal_maximum (P : Presentation K) (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (t : Trace ρ P.left.raw P.right.raw p) :
    IsGreatest {i : ℤ | ∃ J, BallRemoval K J i} (sphericalCount s) := by
  have a : KnotCounts K (components s) (sphericalCount s) := ⟨P,ρ,s,p,h,u,t,rfl,rfl⟩
  obtain ⟨J,Q,f,_⟩ := full_replacement P t
  exact ⟨⟨J,ball_removal f (P.isKnot h) (Q.isKnot (f.connected h))⟩,
    fun _ ⟨_,b⟩ => (b.bound a.cover).2.1⟩

end Jones.Arborescent.Pillow.Geometry.Direct
