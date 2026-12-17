import ArborescentTopology.SphereRemoval

/-!
# Keeping any prescribed number of the removable factors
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

open Redraw Trimming

def CappedRemoval (K : Set RoundThree) (i : ℤ) :=
  ∃ (A : Set Ball) (n : ℤ), Collared A ∧ Draws A n ∧ Trim K (closeCap A) i

theorem CappedRemoval.combine (c : Cut K L M) (l : CappedRemoval L i)
    (r : CappedRemoval M j) : CappedRemoval K (i+j) := by
  obtain ⟨A,n,a,p,u⟩ := l
  obtain ⟨B,m,b,q,v⟩ := r
  exact ⟨join A B,_,a.sum b,p.sum q,
    .pair c ⟨A,B,n,m,a,b,p,q,Screen.ambient_refl _,rfl,rfl⟩ u v⟩

theorem capped_children (c : Cut K L M) : CappedRemoval L 0 ∧ CappedRemoval M 0 := by
  obtain ⟨A,B,n,m,a,b,p,q,_,rfl,rfl⟩ := c
  exact ⟨⟨A,n,a,p,.keep (Screen.ambient_refl _)⟩,⟨B,m,b,q,.keep (Screen.ambient_refl _)⟩⟩

theorem partial_removal (h : Trim K J n) : 0 ≤ n ∧ ∀ i, 0 < i → i ≤ n → CappedRemoval K i := by
  induction h with
  | keep => exact ⟨le_rfl,fun _ a b => (not_lt_of_ge b a).elim⟩
  | discard a _ =>
    refine ⟨zero_le_one,fun i u v => ?_⟩
    rw [show i = 1 by omega]
    exact ⟨_,_,collared_flat,zero,.discard a Trimming.empty⟩
  | @pair K L M J n m U V c _ _ _ l r =>
    obtain ⟨a,b⟩ := capped_children c
    refine ⟨add_nonneg l.1 r.1,fun i u v => ?_⟩
    let j := min i n
    have d : 0 ≤ j := le_min u.le l.1
    have f : j ≤ i := min_le_left _ _
    have p : CappedRemoval L j := d.eq_or_lt.elim (fun e => e ▸ a)
      (fun z => l.2 _ z (min_le_right _ _))
    have q : CappedRemoval M (i-j) := (sub_nonneg.mpr f).eq_or_lt.elim (fun e => e ▸ b)
      (fun z => r.2 _ z (by unfold j;omega))
    simpa using p.combine c q

theorem KnotCounts.partial (a : KnotCounts K n m) (l : 0 ≤ i) (r : i ≤ m) :
    ∃ J, BallRemoval K J i ∧ KnotCounts J (n-i) (m-i) := by
  obtain ⟨P,ρ,s,p,h,u,t,rfl,rfl⟩ := id a
  rcases l.eq_or_lt with e|e
  · subst i
    exact ⟨K,.keep (Screen.ambient_refl _),by simpa using a⟩
  obtain ⟨_,_,b,_⟩ := full_replacement P t
  obtain ⟨A,_,_,w,g⟩ := (partial_removal b).2 i e r
  obtain ⟨Q,_⟩ := (Trimming.capped w).presentation (Screen.ambient_refl _)
  exact ⟨_,ball_removal g (P.isKnot h) (Q.isKnot (g.connected h)),trim_counts g a⟩

end Jones.Arborescent.Pillow.Geometry.Direct
