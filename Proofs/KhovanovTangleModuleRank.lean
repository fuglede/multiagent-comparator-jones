import Init.Data.Rat.Lemmas

/-! The two-summand case of the module comparison for a proper rational
tangle replacement. The modules have one free polynomial summand and
cyclic torsion summands, with multiplication by the Bar–Natan parameter
represented by a shift of coefficients. -/

namespace Jones.Khovanov.TangleModule

/-- The left coordinates are the coefficients in the free summand. The
right coordinates are indexed by a cyclic summand and a power of H. -/
abbrev Coordinate (n : Nat) := Nat ⊕ (Fin n × Nat)

/-- Coefficients in `ℚ[H] ⊕ ⨁ i, ℚ[H]/(H ^ powers i)`. -/
@[ext] structure Element {n : Nat} (powers : Fin n → Nat) where
  coeff : Coordinate n → Rat
  freeSupport : ∃ bound, ∀ k, bound ≤ k → coeff (.inl k) = 0
  torsionSupport : ∀ i k, powers i ≤ k → coeff (.inr (i, k)) = 0

variable {m n : Nat} {powers : Fin m → Nat} {target : Fin n → Nat}

instance : Zero (Element powers) := ⟨⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩⟩

@[simp] theorem zero_coeff (k : Coordinate m) : (0 : Element powers).coeff k = 0 := rfl

/-- The combination `u - a • v`. -/
def subScaled (u : Element powers) (a : Rat) (v : Element powers) : Element powers where
  coeff k := u.coeff k - a * v.coeff k
  freeSupport := by
    obtain ⟨p, hu⟩ := u.freeSupport
    obtain ⟨q, hv⟩ := v.freeSupport
    exact ⟨max p q, fun k hk => by
      rw [hu k (by omega), hv k (by omega), Rat.mul_zero, Rat.sub_self]⟩
  torsionSupport i k hk := by rw [u.torsionSupport i k hk, v.torsionSupport i k hk, Rat.mul_zero, Rat.sub_self]

@[simp] theorem subScaled_self (u : Element powers) : subScaled u 1 u = 0 := by
  ext k
  simp [subScaled, Rat.one_mul, Rat.sub_self]

/-- Multiply every summand by H and reduce the cyclic summands modulo
its defining power. -/
def mulH (u : Element powers) : Element powers where
  coeff
    | .inl 0 => 0
    | .inl (k + 1) => u.coeff (.inl k)
    | .inr (_, 0) => 0
    | .inr (i, k + 1) => if k + 1 < powers i then u.coeff (.inr (i, k)) else 0
  freeSupport := by
    obtain ⟨bound, support⟩ := u.freeSupport
    refine ⟨bound + 1, ?_⟩
    rintro (_ | k) hk
    · rfl
    · exact support k (by omega)
  torsionSupport i k hk := by
    cases k with
    | zero => rfl
    | succ k =>
      change (if k + 1 < powers i then u.coeff (.inr (i, k)) else 0) = 0
      exact ite_eq_right (by omega)

/-- The linear map on coefficient vectors induced by a module map. -/
structure LinearMap (powers : Fin m → Nat) (target : Fin n → Nat) where
  apply : Element powers → Element target
  map_subScaled : ∀ u a v, apply (subScaled u a v) = subScaled (apply u) a (apply v)

instance : CoeFun (LinearMap powers target) (fun _ => Element powers → Element target) :=
  ⟨LinearMap.apply⟩

@[simp] theorem LinearMap.map_zero (f : LinearMap powers target) : f 0 = 0 := by
  simpa only [subScaled_self] using f.map_subScaled 0 1 0

private def monomial (i : Fin m) (k : Nat) (allowed : k < powers i) : Element powers where
  coeff
    | .inl _ => 0
    | .inr (j, l) => if j = i ∧ l = k then 1 else 0
  freeSupport := ⟨0, fun _ _ => rfl⟩
  torsionSupport j l outside := by
    apply ite_eq_right
    rintro ⟨rfl, rfl⟩
    omega

private theorem mulH_monomial_coeff (i j : Fin m) (k l : Nat) (allowed : k < powers i) :
    (mulH (monomial i k allowed)).coeff (.inr (j, l)) =
      if j = i ∧ l = k + 1 ∧ l < powers i then 1 else 0 := by
  cases l with
  | zero => simp [mulH]
  | succ l =>
    by_cases same : j = i
    · subst j
      by_cases good : l + 1 < powers i <;> simp [mulH, monomial, good]
    · simp [mulH, monomial, same]

private theorem mulH_monomial (i : Fin m) (k : Nat) (allowed : k + 1 < powers i) :
    mulH (monomial i k (by omega)) = monomial i (k + 1) allowed := by
  ext s
  rcases s with (_ | k) | ⟨j, l⟩
  · rfl
  · rfl
  · rw [mulH_monomial_coeff]
    by_cases same : l = k + 1 <;> simp [monomial, same, allowed]

private theorem mulH_top_monomial (i : Fin m) (k : Nat) (top : k + 1 = powers i) :
    mulH (monomial (powers := powers) i k (by omega)) = 0 := by
  ext s
  rcases s with (_ | k) | ⟨j, l⟩
  · rfl
  · rfl
  · rw [mulH_monomial_coeff, zero_coeff]
    apply ite_eq_right
    rintro ⟨_, rfl, above⟩
    omega

private theorem ker_free_zero {u : Element powers} (closed : mulH u = 0) (k : Nat) :
    u.coeff (.inl k) = 0 := congrArg (fun v : Element powers => v.coeff (.inl (k + 1))) closed

private theorem ker_nonzero_at_top {u : Element powers} (closed : mulH u = 0) (i : Fin m) (k : Nat)
    (nonzero : u.coeff (.inr (i, k)) ≠ 0) : k + 1 = powers i := by
  have below : k < powers i := by
    apply Nat.lt_of_not_ge
    exact fun h => nonzero (u.torsionSupport i k h)
  have next : ¬ k + 1 < powers i := by
    intro h
    have atNext := congrArg (fun v : Element powers => v.coeff (.inr (i, k + 1))) closed
    exact nonzero (by simpa [mulH, h] using atNext)
  omega

private theorem ker_support_unique (small : m ≤ 1) {u v : Element powers}
    (hu : mulH u = 0) (hv : mulH v = 0) {s t : Coordinate m}
    (hs : u.coeff s ≠ 0) (ht : v.coeff t ≠ 0) : s = t := by
  rcases s with s | ⟨i, s⟩
  · exact (hs (ker_free_zero hu s)).elim
  rcases t with t | ⟨j, t⟩
  · exact (ht (ker_free_zero hv t)).elim
  have eq : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst j
  have topS := ker_nonzero_at_top hu i s hs
  have topT := ker_nonzero_at_top hv i t ht
  have : s = t := by omega
  subst t
  rfl

private theorem ker_spans_of_dimension_le_one (small : m ≤ 1) {u v : Element powers}
    (hu : mulH u = 0) (hv : mulH v = 0) (nonzero : u ≠ 0) : ∃ a, subScaled v a u = 0 := by
  classical
  have existsCoord : ∃ s, u.coeff s ≠ 0 := by
    apply Classical.byContradiction
    intro none
    apply nonzero
    ext s
    rw [zero_coeff]
    apply Classical.byContradiction
    exact fun h => none ⟨s, h⟩
  obtain ⟨s, nonzeroAt⟩ := existsCoord
  refine ⟨v.coeff s / u.coeff s, ?_⟩
  ext t
  by_cases same : t = s
  · subst t
    simp [subScaled, Rat.div_mul_cancel nonzeroAt, Rat.sub_self]
  · have zeroAt (w : Element powers) (closed : mulH w = 0) : w.coeff t = 0 := by
      apply Classical.byContradiction
      exact fun h => same (ker_support_unique small closed hu h nonzeroAt)
    simp [subScaled, zeroAt v hv, zeroAt u hu, Rat.mul_zero, Rat.sub_self]

@[simp] theorem subScaled_zero (u : Element powers) (a : Rat) : subScaled u a 0 = u := by
  ext k
  simp [subScaled, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem monomial_nonzero (i : Fin m) (k : Nat) (allowed : k < powers i) :
    monomial i k allowed ≠ 0 := by
  intro eq
  have atI := congrArg (fun u : Element powers => u.coeff (.inr (i, k))) eq
  simp [monomial] at atI

private theorem monomial_subScaled_nonzero (i j : Fin m) (different : i ≠ j) (k l : Nat)
    (ok : k < powers i) (ol : l < powers j) (a : Rat) :
    subScaled (monomial i k ok) a (monomial j l ol) ≠ 0 := by
  intro eq
  have atI := congrArg (fun u : Element powers => u.coeff (.inr (i, k))) eq
  simp [subScaled, monomial, different, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at atI

private theorem monomial_preimage_top (i : Fin m) (enough : 2 ≤ powers i) :
    ∃ u, mulH u = monomial (powers := powers) i (powers i - 1) (by omega) := by
  refine ⟨monomial i (powers i - 2) (by omega), ?_⟩
  rw [mulH_monomial i (powers i - 2) (by omega)]
  have height : powers i - 2 + 1 = powers i - 1 := by omega
  ext s
  rcases s with s | ⟨j,l⟩
  · rfl
  · simp [monomial, height]

/-- If multiplication by H factors in both directions and two source
summands have exponent at least two, the target has at least two cyclic
summands. The comparison uses only the supplied maps on coefficients. -/
theorem two_summands_of_factorization
    (f : LinearMap powers target) (g : LinearMap target powers)
    (sourceFactor : ∀ u, g (f u) = mulH u)
    (targetFactor : ∀ v, f (g v) = mulH v)
    {i j : Fin m} (different : i ≠ j) (exponentI : 2 ≤ powers i) (exponentJ : 2 ≤ powers j) : 2 ≤ n := by
  apply Classical.byContradiction
  intro few
  have thin {p q : Element target} (hp : mulH p = 0) (hq : mulH q = 0) (pNZ : p ≠ 0) :
      ∃ a, subScaled q a p = 0 := ker_spans_of_dimension_le_one (by omega) hp hq pNZ
  let x := monomial (powers := powers) i (powers i - 1) (by omega)
  let y := monomial (powers := powers) j (powers j - 1) (by omega)
  have xNZ : x ≠ 0 := monomial_nonzero i _ _
  have xKer : mulH x = 0 := mulH_top_monomial i _ (by omega)
  have yKer : mulH y = 0 := mulH_top_monomial j _ (by omega)
  have xIndependent (a : Rat) : subScaled x a y ≠ 0 :=
    monomial_subScaled_nonzero i j different _ _ _ _ a
  have yIndependent (a : Rat) : subScaled y a x ≠ 0 :=
    monomial_subScaled_nonzero j i (Ne.symm different) _ _ _ _ a
  obtain ⟨u, uLift⟩ := monomial_preimage_top i exponentI
  obtain ⟨v, vLift⟩ := monomial_preimage_top j exponentJ
  change mulH u = x at uLift
  change mulH v = y at vLift
  have mapsKer {z : Element powers} (closed : mulH z = 0) : mulH (f z) = 0 := by
    rw [← targetFactor, sourceFactor, closed, f.map_zero]
  have image_nonzero {s t preS preT : Element powers} (sKer : mulH s = 0) (tKer : mulH t = 0)
      (liftS : mulH preS = s) (liftT : mulH preT = t) (fNZ : f s ≠ 0)
      (independent : ∀ a, subScaled t a s ≠ 0) : False := by
    obtain ⟨a, combination⟩ := thin (mapsKer sKer) (mapsKer tKer) fNZ
    let w := subScaled (f preT) a (f preS)
    have wImage : g w = subScaled t a s := by
      rw [show w = subScaled (f preT) a (f preS) from rfl, g.map_subScaled,
        sourceFactor, sourceFactor, liftT, liftS]
    have wKer : mulH w = 0 := by
      rw [← targetFactor, wImage, f.map_subScaled, combination]
    obtain ⟨b, imageCombination⟩ := thin (mapsKer sKer) wKer fNZ
    have rel := congrArg g imageCombination
    rw [g.map_subScaled, wImage, sourceFactor, sKer, subScaled_zero, g.map_zero] at rel
    exact independent a rel
  by_cases fX : f x = 0
  · by_cases fY : f y = 0
    · have uKer : mulH (f u) = 0 := by rw [← targetFactor, sourceFactor, uLift, fX]
      have vKer : mulH (f v) = 0 := by rw [← targetFactor, sourceFactor, vLift, fY]
      have uNZ : f u ≠ 0 := by
        intro eq
        apply xNZ
        rw [← uLift, ← sourceFactor, eq, g.map_zero]
      obtain ⟨a, combination⟩ := thin uKer vKer uNZ
      have rel := congrArg g combination
      rw [g.map_subScaled, sourceFactor, sourceFactor, uLift, vLift, g.map_zero] at rel
      exact yIndependent a rel
    · exact image_nonzero yKer xKer vLift uLift fY xIndependent
  · exact image_nonzero xKer yKer uLift vLift fX yIndependent

/-- The factorization prevents a rank-five source from having a
replacement of reduced rational rank below five. The source rank and
vanishing exponent-one count come from the instanton comparison. -/
theorem replacement_rank_ge_five_of_factorization
    (f : LinearMap powers target) (g : LinearMap target powers)
    (sourceFactor : ∀ u, g (f u) = mulH u)
    (targetFactor : ∀ v, f (g v) = mulH v)
    (sourceRank : 1 + 2 * m = 5) (positive : ∀ i, 0 < powers i)
    (noFirstOrder : (List.ofFn powers).count 1 = 0)
    (targetRank : Nat) (targetBalance : targetRank = 1 + 2 * n) : 5 ≤ targetRank := by
  have mEq : m = 2 := by omega
  subst m
  have enough (i : Fin 2) : 2 ≤ powers i := by
    have oneFree := List.count_eq_zero.mp noFirstOrder
    have present : powers i ∈ List.ofFn powers := List.mem_ofFn.mpr ⟨i, rfl⟩
    have notOne : powers i ≠ 1 := fun h => oneFree (h ▸ present)
    have pos := positive i
    omega
  have targetBound := two_summands_of_factorization f g sourceFactor targetFactor
    (i := (0 : Fin 2)) (j := 1) (by decide) (enough 0) (enough 1)
  omega

end Jones.Khovanov.TangleModule
