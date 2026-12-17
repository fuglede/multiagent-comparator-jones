import ArborescentTopology.GridStretch

/-!
# Moving a coordinate through a finite set one rank at a time
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {A : Set ℝ} {a b d x y z : ℝ}

def betweenRanks (A : Set ℝ) (x y : ℝ) := {u ∈ A | withinLeg x y u}

theorem betweenRanks.symm (A : Set ℝ) (x y) :
    betweenRanks A x y = betweenRanks A y x := by
  ext
  simp only [betweenRanks,mem_ofPred,withinLeg,or_comm]

theorem withinLeg.inside (h : withinLeg x y z) : z ∈ uIcc x y := by
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · exact mem_uIcc_of_le p.le q.le
  exact mem_uIcc_of_ge p.le q.le

theorem betweenRanks.shrink (p : y ∈ uIcc x z) :
    betweenRanks A x y ⊆ betweenRanks A x z := by
  rintro a ⟨k,h⟩
  refine ⟨k,?_⟩
  rcases mem_uIcc.mp p with ⟨u,v⟩|⟨u,v⟩ <;> rcases h with ⟨w,r⟩|⟨w,r⟩
  · exact .inl ⟨w,r.trans_le v⟩
  · linarith
  · linarith
  exact .inr ⟨u.trans_lt w,r⟩

theorem betweenRanks.cut (p : A.Finite) (w : (betweenRanks A x y).Nontrivial) :
    ∃ z ∈ uIcc x y, z ∉ A ∧ betweenRanks A x z ⊂ betweenRanks A x y ∧
      betweenRanks A z y ⊂ betweenRanks A x y := by
  obtain ⟨a,r,b,s,u⟩ : ∃ a ∈ betweenRanks A x y, ∃ b ∈ betweenRanks A x y, a < b := by
    obtain ⟨a,r,b,s,u⟩ := w
    rcases u.lt_or_gt with t|t
    · exact ⟨_,r,_,s,t⟩
    exact ⟨_,s,_,r,t⟩
  obtain ⟨z,⟨g,h⟩,k⟩ := (Ioo_infinite u).exists_notMem_finite p
  have t := uIcc_subset_uIcc r.2.inside s.2.inside (mem_uIcc_of_le g.le h.le)
  refine ⟨z,t,k,(ssubset_iff_of_subset (betweenRanks.shrink t)).mpr ?_,?_⟩
  · rcases r.2 with ⟨l,m⟩|⟨l,m⟩
    · exact ⟨_,s,fun v => by rcases v.2 with ⟨i,j⟩|⟨i,j⟩ <;> linarith⟩
    exact ⟨_,r,fun v => by rcases v.2 with ⟨i,j⟩|⟨i,j⟩ <;> linarith⟩
  rw [betweenRanks.symm A z y,betweenRanks.symm A x y]
  rw [uIcc_comm] at t
  apply (ssubset_iff_of_subset (betweenRanks.shrink t)).mpr
  rw [betweenRanks.symm A y x]
  rcases s.2 with ⟨l,m⟩|⟨l,m⟩
  · exact ⟨_,r,fun v => by rcases v.2 with ⟨i,j⟩|⟨i,j⟩ <;> linarith⟩
  exact ⟨_,s,fun v => by rcases v.2 with ⟨i,j⟩|⟨i,j⟩ <;> linarith⟩

theorem by_ranks (p : A.Finite) (R : ℝ → ℝ → Prop)
    (j : ∀ a b d, R a b → R b d → R a d) (r : x ∉ A) (s : y ∉ A)
    (h : ∀ a ∈ uIcc x y, ∀ b ∈ uIcc x y, a ∉ A → b ∉ A →
      (betweenRanks A a b).Subsingleton → R a b) : R x y := by
  have t (n : ℕ) (a b) (l : a ∈ uIcc x y) (m : b ∈ uIcc x y)
      (u : a ∉ A) (v : b ∉ A) (e : (betweenRanks A a b).ncard = n) : R a b := by
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
      by_cases w : (betweenRanks A a b).Subsingleton
      · exact h a l b m u v w
      obtain ⟨z,g,q,d,f⟩ := betweenRanks.cut p (not_subsingleton_iff.mp w)
      have k := uIcc_subset_uIcc l m g
      have c : (betweenRanks A a b).Finite := p.subset (fun _ a => a.1)
      exact j a z b (ih _ ((ncard_lt_ncard d c).trans_eq e) _ _ l k u q rfl)
        (ih _ ((ncard_lt_ncard f c).trans_eq e) _ _ k m q v rfl)
  exact t _ x y left_mem_uIcc right_mem_uIcc r s rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
