import ArborescentTopology.SeifertFeedback

/-!
# The branched double group needs fewer generators than the Seifert circle count
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

variable {D : Crossings K n} {P : Projection K n} {e : Angle ≃ₜ K}
variable {v w : Visit n} {a b : ℝ} {π : Equiv.Perm (Visit n)}

variable {S : Set (Visit n)}

open Direct Holonomy Periods
variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem Projection.one_per_circle (t : Projection K n) (z : 0 < n) (p : Next (D.index e) π) :
    ∃ S, Feedback π S ∧ S.ncard = seifertCount π ∧
      Function.Bijective (fun v : S => circleOf π v.val) := by
  obtain ⟨A⟩ := atlas t D e
  obtain ⟨B,_⟩ := A.planar z p
  obtain ⟨S,u,f⟩ := B.transversal z
  exact ⟨S,u,(Nat.card_coe_set_eq S).symm.trans (Nat.card_congr (Equiv.ofBijective _ f)),f⟩

theorem Projection.seifert_generators (t : Projection K n) (z : 0 < n)
    (p : Next (D.index e) π) (h : BranchMap r τ K) (j : Standard τ) (w : W) :
    ∃ b : Fin (seifertCount π - 1) → FundamentalGroup W w,
      Subgroup.closure (Set.range b) = ⊤ := by
  obtain ⟨S,f,l,_⟩ := t.one_per_circle z p
  have r := (Set.ncard_pos (Set.toFinite S)).mpr (f.nonempty z)
  exact f.generates z p t h j w (by omega)

theorem Projection.seifert_rank (t : Projection K n) (z : 0 < n)
    (p : Next (D.index e) π) (h : BranchMap r τ K) (j : Standard τ) (w : W)
    [Group.FG (FundamentalGroup W w)] :
    Group.rank (FundamentalGroup W w) + 1 ≤ seifertCount π := by
  obtain ⟨_,f,l,_⟩ := t.one_per_circle z p
  exact (f.rank z p t h j w).trans l.le

theorem Projection.seifert_lower {a b : ℤ} (t : Projection K n) (z : 0 < n)
    (p : Next (D.index e) π) (k : KnotCounts K a b) :
    2*a + 1 ≤ (seifertCount π : ℤ) := by
  obtain ⟨P,_,_,_,i,_⟩ := id k
  obtain ⟨_,_,_,h,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  have := standard_fg P i h j w
  have := t.seifert_rank z p h j w
  have := k.rank h j w
  omega

end Jones.Arborescent.Pillow.Geometry.Screen
