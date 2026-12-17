import ArborescentTopology.Feedback

/-!
# Bounding the rank of the double cover by feedback edges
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

open Direct Holonomy
variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem Feedback.generates (f : Feedback π S) (z : 0 < n) (p : Next (D.index e) π)
    (t : Projection K n) (h : BranchMap r τ K) (j : Standard τ) (w : W) {m : ℕ}
    (l : S.ncard = m+1) :
    ∃ b : Fin m → FundamentalGroup W w, Subgroup.closure (Set.range b) = ⊤ := by
  obtain ⟨x,q,a⟩ := f.select z p (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq S).trans l))
  obtain ⟨_,⟨U⟩⟩ := D.point_seeds t ⟨e⟩ z q a
  exact U.generators h j w

theorem Feedback.rank (f : Feedback π S) (z : 0 < n) (p : Next (D.index e) π)
    (t : Projection K n) (h : BranchMap r τ K) (j : Standard τ) (w : W)
    [Group.FG (FundamentalGroup W w)] :
    Group.rank (FundamentalGroup W w) + 1 ≤ S.ncard := by
  obtain ⟨m,k⟩ := Nat.exists_eq_succ_of_ne_zero (((Set.ncard_pos (Set.toFinite S)).mpr (f.nonempty z)).ne')
  obtain ⟨b,l⟩ := f.generates z p t h j w k
  have v : {x | x ∈ List.ofFn b} = Set.range b := Set.ext fun _ => List.mem_ofFn
  have a := rank_list (List.ofFn b) (by rwa [v])
  rw [List.length_ofFn] at a
  omega

/-- Edges running backwards or within one level always form a feedback set. -/
def descents (π : Equiv.Perm (Visit n)) (o : Fin n → ℕ) :=
  {u : Visit n | o (π u).1 ≤ o u.1}

theorem feedback_descents (π : Equiv.Perm (Visit n)) (o : Fin n → ℕ) :
    Feedback π (descents π o) := by
  intro M b
  have := b.to_subtype
  obtain ⟨i,u⟩ := Finite.exists_min (fun i : M => o i.val)
  refine ⟨i.val,i.prop,fun v => or_iff_not_imp_right.mpr fun q => ?_⟩
  simp only [descents,Set.mem_ofPred_eq,Equiv.apply_symm_apply]
  exact u ⟨_,not_not.mp q⟩

theorem Projection.descents_rank (t : Projection K n) (z : 0 < n)
    (p : Next (D.index e) π) (o : Fin n → ℕ) (h : BranchMap r τ K) (j : Standard τ)
    (w : W) [Group.FG (FundamentalGroup W w)] :
    Group.rank (FundamentalGroup W w) + 1 ≤ (descents π o).ncard :=
  (feedback_descents π o).rank z p t h j w

end Jones.Arborescent.Pillow.Geometry.Screen
