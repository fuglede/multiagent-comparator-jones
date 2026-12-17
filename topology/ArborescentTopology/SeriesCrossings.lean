import ArborescentTopology.ScoreGrowth

/-!
# Linear lower and upper bounds on minimum crossings for every hand count
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

attribute [local instance] Branched.two_pos

open Direct Branched Charts Diagram Screen Raw Three

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W} {n p k : ℕ}

theorem count_lower (a : 4 ≤ n) (b : p ≤ n)
    (d : BranchMap r τ (Series.knot n p)) (j : Standard τ) (w : W) :
    120 * 6^(n-4) < Nat.card (FundamentalGroup W w →* A5) := by
  have t := cover_count (by omega : 0 < n) b d j w
  have l : (120:ℤ)*6^(n-4) < (Nat.card (FundamentalGroup W w →* A5):ℤ) := by
    rw [t]
    linarith [mul_le_mul scale_lower (tally_growth a b) (by positivity) scale_pos.le]
  exact_mod_cast l

theorem count_upper {K : Set RoundThree} (h : HasProjection K (k+1))
    (d : BranchMap r τ K) (j : Standard τ) (i : IsCircle K) (w : W) :
    Nat.card (FundamentalGroup W w →* A5) ≤ 60 ^ (k/2) := by
  obtain ⟨f,t⟩ := h.half d j i w
  let l (m : FundamentalGroup W w →* A5) : Fin (k/2) → A5 := m ∘ f
  have v : Function.Injective l := by
    intro m g u
    apply MonoidHom.eq_of_eqOn_dense t
    rintro _ ⟨i,rfl⟩
    exact congrFun u i
  simpa only [Nat.card_fun,Nat.card_fin,order_alt] using Nat.card_le_card_of_injective l v

theorem compare_exponents (a : 4 ≤ n) (h : 120 * 6^(n-4) < 60 ^ (k/2)) :
    6*n ≤ 7*(k+1) := by
  have d : 2 ≤ k/2 := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0 < 60) (show k/2 ≤ 1 by omega)
    have : 0 < 6^(n-4) := by positivity
    omega
  let m := k/2-2
  have b : 6^n < 6^6 * 60^m := calc
    6^n = 6^4 * 6^(n-4) := by rw [← pow_add,Nat.add_sub_of_le a]
    _ ≤ 11 * (120 * 6^(n-4)) := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (by decide)
    _ < 11 * 60^(k/2) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 6^6 * 60^m := by
      rw [show k/2 = 2+m by unfold m;omega,pow_add,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
  have v : 6^(n*3) < 6^(18+7*m) := calc
    6^(n*3) < (6^6 * 60^m)^3 := by rw [pow_mul];exact Nat.pow_lt_pow_left b (by decide)
    _ ≤ 6^(18+7*m) := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm m 3,pow_add,pow_mul 6 7,pow_mul 60 3]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 60^3 ≤ 6^7) m)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 6)).mp v
  unfold m at *
  omega

theorem linear_crossings (a : 0 < n) (b : p ≤ n) :
    6*n ≤ 7*crossings (Series.knot n p) ∧ crossings (Series.knot n p) ≤ 11*(n+1) := by
  let P : Presentation (Series.knot n p) := ⟨Series.left n p, Series.right, ambient_refl _⟩
  have i : IsCircle (Series.knot n p) := ((Series.family n a).1 ⟨p,by omega⟩).1
  obtain ⟨v,u⟩ := minimum P
  refine ⟨?_,u.trans_eq (Series.balls n p a b)⟩
  have g := crossings_three P i.connected (.inl (Series.moments n p a b).1) (family_nontrivial a b)
  by_cases t : 4 ≤ n
  · obtain ⟨m,_,_,_,d,j,_⟩ := standard_splice (FamilyPoly.input n p) Examples.partner
    obtain ⟨w⟩ := m.paths.nonempty
    generalize crossings (Series.knot n p) = c at v g ⊢
    cases c with
    | zero => omega
    | succ k =>
      exact compare_exponents t ((count_lower t b d j w).trans_le (count_upper v d j i w))
  omega

end Jones.Arborescent.Pillow.Geometry.FiveLetter
