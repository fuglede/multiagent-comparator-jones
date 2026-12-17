import ArborescentTopology.FiniteCriterion

/-!
# Uniqueness of the connected tensor on all marked presentations of a finite-group cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {ρ : Marks}
    {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z}

variable {n : ℚ}

theorem finite_level (u : HasTensorLevel W ρ n) (x : W)
    (h : Finite (FundamentalGroup W x)) :
    (n = 0 ∧ Nonempty (W ≃ₜ RoundThree)) ∨
    (n = 1 ∧ Nonempty (W ≃ₜ trefoilSurgery.Space)) := by
  obtain ⟨K,r,τ,_,_,_,_,z,p,d,j,a,b,m,t,rfl⟩ := u
  obtain ⟨Q,_⟩ := draw_presentation a b
  let P : Presentation K := ⟨_,_,m.trans Q.realizes⟩
  have := cover_paths P d j
  have v := (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
  rw [LMO.connected_eq v]
  rcases finite_trace d j (finite_at_base h) t a b m with l|⟨l,f⟩
  · have c := circle_sound (Moves.from_trace t l) _ _ a b
    exact .inl ⟨by rw [(Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.1.mpr l,Int.cast_zero],
      Comparison.sphere_of_unknot d j (m.trans c)⟩
  exact .inr ⟨by rw [(Connector.first_iff v).mpr l,Int.cast_one],factor_surgery d j f⟩

theorem finite_formula (u : HasTensorLevel W ρ n) (x : W)
    (h : Finite (FundamentalGroup W x)) :
    (Nat.card (FundamentalGroup W x) : ℚ) = 1 + 119 * n := by
  rcases finite_level u x h with ⟨rfl,e⟩|⟨rfl,⟨e⟩⟩
  · have := Graph.simple_of_round e
    rw [Nat.card_unique]
    norm_num
  rw [(surgery_group e x).2]
  norm_num

theorem finite_invariant {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ρ' : Marks} {k : ℚ} (e : W ≃ₜ X) (x : W) (h : Finite (FundamentalGroup W x))
    (u : HasTensorLevel W ρ n) (v : HasTensorLevel X ρ' k) : n = k := by
  obtain ⟨f⟩ := Alexander.loop_equivalence e x
  have a := finite_formula u x h
  have b := finite_formula v (e x) (Finite.of_injective _ f.symm.injective)
  rw [Nat.card_congr f.toEquiv] at a
  linarith

omit [CompactSpace W] [T2Space W] in
theorem presented_level (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (t : Trace ρ P.left.raw P.right.raw p) : HasTensorLevel W ρ (LMO.connected z) := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact ⟨K,_,_,_,_,_,_,z,p,d,j,a,b,
    P.realizes.trans ((numerator_relative l r).symm.transport Three.round),t,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Direct
