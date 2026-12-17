import ArborescentTopology.PartialRemoval

/-!
# Equality of the sets of attainable removal counts on knots, covers and groups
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

open Graph (SphereRemoval Removes)

theorem BallRemoval.lift {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {f : Z → RoundThree} {δ : Z → Z}
    (b : BallRemoval K J i) (a : IsCircle K)
    (d : BranchMap r τ K) (j : Standard τ) (q : BranchMap f δ J) (o : Standard δ) :
    SphereRemoval W Z i := by
  induction b generalizing W Z with
  | keep h =>
    obtain ⟨H,_,t⟩ := h
    obtain ⟨e,_⟩ := Comparison.lift_pair d q j o (H.atTime 1) t
    exact .keep (j.manifold d a.connected.nonempty) e
  | discard u v =>
    exact .discard (factor_surgery d j u).some (Comparison.sphere_of_unknot q o v).some
  | pair h k _ _ l v =>
    obtain ⟨_,x,y⟩ := h.geometric
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,c,_,g,b,_,s⟩ := ball_lift h d j (j.extension d)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,t,u,_,m,w,_,z⟩ := ball_lift k q o (o.extension q)
    exact .pair (j.manifold d a.connected.nonempty) (o.manifold q k.1.connected.nonempty)
      s z (l x p c t u) (v y g b m w)

theorem CoverCounts.lift (a : CoverCounts K n m) (b : BallRemoval K J i)
    (d : BranchMap r τ K) (j : Standard τ) : Removes W i := by
  obtain ⟨_,_,_,_,_,_,f,o,_⟩ := (b.counts a).admit
  exact ⟨_,_,b.lift a.1 d j f o⟩

theorem KnotCounts.interval (a : KnotCounts K n m) (d : BranchMap r τ K)
    (j : Standard τ) (w : W) :
    ((∃ J, BallRemoval K J i) ↔ 0 ≤ i ∧ i ≤ m) ∧
    (Removes W i ↔ 0 ≤ i ∧ i ≤ m) ∧
    (FiveSummand (FundamentalGroup W w) i ↔ 0 ≤ i ∧ i ≤ m) := by
  have b : (∃ J, BallRemoval K J i) → Removes W i :=
    fun ⟨_,t⟩ => a.cover.lift t d j
  have c : Removes W i → FiveSummand (FundamentalGroup W w) i := fun u => u.summand w
  have v : FiveSummand (FundamentalGroup W w) i → 0 ≤ i ∧ i ≤ m :=
    fun u => u.bound (a.cover.group d j w).2
  have p : 0 ≤ i ∧ i ≤ m → ∃ J, BallRemoval K J i := by
    rintro ⟨l,r⟩
    obtain ⟨J,t,_⟩ := a.partial l r
    exact ⟨J,t⟩
  exact ⟨⟨v ∘ c ∘ b,p⟩,⟨v ∘ c,b ∘ p⟩,v,c ∘ b ∘ p⟩

theorem removal_interval (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (t : Trace ρ P.left.raw P.right.raw p) :
    ((∃ J, BallRemoval K J i) ↔ 0 ≤ i ∧ i ≤ sphericalCount s) ∧
    (Removes W i ↔ 0 ≤ i ∧ i ≤ sphericalCount s) ∧
    (FiveSummand (FundamentalGroup W w) i ↔ 0 ≤ i ∧ i ≤ sphericalCount s) :=
  KnotCounts.interval (n := components s) ⟨P,ρ,s,p,h,u,t,rfl,rfl⟩ d j w

end Jones.Arborescent.Pillow.Geometry.Direct
