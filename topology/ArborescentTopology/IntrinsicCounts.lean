import ArborescentTopology.RecognizeTrace

/-!
# An intrinsic count formula for signed (2,3,5) sums and independence of the marked tensor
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

theorem recognize_presentation (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (t : Trace ρ P.left.raw P.right.raw p) :
    Recognizes W (Parts235 z) z.score.level.toNat := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact recognize_trace t a b
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round)) d j

theorem count_formula {n : ℚ} (u : HasTensorLevel W ρ n) (h : RestrictedLoops W) (x : W) :
    ∃ k : ℕ, n = k ∧ Holonomy.count x = multiplicity ^ k := by
  obtain ⟨K,r,τ,_,_,_,_,z,p,d,j,a,b,m,t,rfl⟩ := u
  have q := recognize_trace t a b m d j
  have v := (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
  have k := (z.bounds v).1.1
  refine ⟨_,?_,q.2 (q.1.mp h) x⟩
  rw [LMO.connected_eq v,← Int.cast_natCast,Int.toNat_of_nonneg k]

theorem restricted_invariant {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ρ' : Marks} {k n : ℚ} (e : W ≃ₜ X) (h : RestrictedLoops W)
    (u : HasTensorLevel W ρ n) (v : HasTensorLevel X ρ' k) : n = k := by
  have w : Nonempty W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,d,_⟩ := u
    have := round_simply_connected
    exact d.quotient.surjective.nonempty
  obtain ⟨x⟩ := w
  obtain ⟨a,rfl,i⟩ := count_formula u h x
  obtain ⟨b,rfl,j⟩ := count_formula v (h.move e.symm) (e x)
  have f : a = b := Nat.pow_right_injective multiple (i.symm.trans ((count_move e x).trans j))
  rw [f]

theorem sharp_parts (a : Connector.sharp z) : Parts235 z := by
  induction z with
  | empty => exact True.intro
  | single _ => exact a.1
  | split _ _ => exact False.elim a
  | sum _ _ l r => exact ⟨l a.1,r a.2⟩

theorem restricted_curvature (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (i : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (h : RestrictedLoops W) (t : Trace ρ P.left.raw P.right.raw p) :
    (curvature P.coefficients : ℚ) = 48 * LMO.connected z :=
  parts_presented P i u t ((recognize_presentation P d j t).1.mp h)

theorem lower_equality_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (i : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (t : Trace ρ P.left.raw P.right.raw p) (e : z.score.curvature = curvature P.coefficients) :
    (curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔ RestrictedLoops W := by
  refine ⟨?_,fun h => restricted_curvature P d j i u h t⟩
  intro a
  have v := (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
  rw [LMO.connected_eq v,← e] at a
  exact (recognize_presentation P d j t).1.mpr
    (sharp_parts ((Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.2.2.2.1 (by exact_mod_cast a)))

end Jones.Arborescent.Pillow.Geometry.Direct
