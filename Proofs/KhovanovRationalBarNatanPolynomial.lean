import Proofs.KhovanovRationalBarNatanSquare

/-! The signed rational Bar–Natan braid complex on finitely supported
H coefficients, with its concrete H and H² quotients. -/

namespace Jones.Khovanov.RationalBarNatan

open UnreducedCube (ReducedCochain TruncatedCochain rationalReducedCorrection rationalReducedCorrection_square
  reducedCorrection_anticommutes truncatedDifferential truncatedMulH)
open RationalFiltration (add sub scale zero)

/-- A polynomial cochain in H, with a reduced cochain in each coefficient. -/
@[ext] structure PolynomialCochain {n : Nat} (word : BraidWord n) where
  coeff : Nat → ReducedCochain word
  finite : ∃ cutoff, ∀ k ≥ cutoff, coeff k = zero

variable {n : Nat} {word : BraidWord n}

namespace PolynomialCochain

def zeroPolynomial (word : BraidWord n) : PolynomialCochain word := ⟨fun _ => zero, ⟨0, fun _ _ => rfl⟩⟩

private theorem cochain_zero_add (v : ReducedCochain word) : add zero v = v :=
  funext (fun t => Rat.zero_add (v t))

/-- The signed rational differential `d + H δ` on all H coefficients. -/
def differential (v : PolynomialCochain word) : PolynomialCochain word where
  coeff
    | 0 => ReducedScalars.rationalLinear word (v.coeff 0)
    | k + 1 => add (ReducedScalars.rationalLinear word (v.coeff (k + 1)))
        (rationalReducedCorrection word (v.coeff k))
  finite := by
    obtain ⟨cutoff, bounded⟩ := v.finite
    refine ⟨cutoff + 1, ?_⟩
    rintro (_ | k) hk
    · omega
    · change add (ReducedScalars.rationalLinear word (v.coeff (k + 1)))
        (rationalReducedCorrection word (v.coeff k)) = zero
      rw [bounded (k + 1) (by omega), bounded k (by omega),
        (ReducedScalars.rationalLinear word).map_zero, (rationalReducedCorrection word).map_zero,
        RationalFiltration.add_zero]

theorem differential_square (v : PolynomialCochain word) : differential (differential v) = zeroPolynomial word := by
  apply PolynomialCochain.ext
  funext k
  let d := ReducedScalars.rationalLinear word
  let δ := rationalReducedCorrection word
  have dSquare (u : ReducedCochain word) : d (d u) = zero := ReducedScalars.rationalDifferential_square u
  cases k with
  | zero => exact dSquare (v.coeff 0)
  | succ k =>
    cases k with
    | zero =>
      change add (d (add (d (v.coeff 1)) (δ (v.coeff 0)))) (δ (d (v.coeff 0))) = zero
      rw [d.map_add, dSquare, cochain_zero_add]
      exact reducedCorrection_anticommutes (v.coeff 0)
    | succ k =>
      change add (d (add (d (v.coeff (k+2))) (δ (v.coeff (k+1)))))
        (δ (add (d (v.coeff (k+1))) (δ (v.coeff k)))) = zero
      rw [d.map_add, δ.map_add, dSquare, rationalReducedCorrection_square (v.coeff k),
        cochain_zero_add, RationalFiltration.add_zero]
      exact reducedCorrection_anticommutes (v.coeff (k+1))

/-- The coefficientwise rational combination `u - a • v`. -/
def subScaled (u : PolynomialCochain word) (a : Rat) (v : PolynomialCochain word) : PolynomialCochain word where
  coeff k := sub (u.coeff k) (scale a (v.coeff k))
  finite := by
    obtain ⟨ku, hu⟩ := u.finite
    obtain ⟨kv, hv⟩ := v.finite
    refine ⟨max ku kv, fun k hk => ?_⟩
    rw [hu k (by omega), hv k (by omega)]
    funext t
    simp [sub, scale, zero, Rat.mul_zero, Rat.sub_self]

/-- The polynomial differential is rational-linear on its coefficients. -/
theorem differential_subScaled (u : PolynomialCochain word) (a : Rat) (v : PolynomialCochain word) :
    differential (subScaled u a v) = subScaled (differential u) a (differential v) := by
  apply PolynomialCochain.ext
  funext k
  let d := ReducedScalars.rationalLinear word
  let δ := rationalReducedCorrection word
  cases k with
  | zero =>
    change d (sub (u.coeff 0) (scale a (v.coeff 0))) = sub (d (u.coeff 0)) (scale a (d (v.coeff 0)))
    rw [d.map_sub, d.map_scale]
  | succ k =>
    change add (d (sub (u.coeff (k+1)) (scale a (v.coeff (k+1)))))
      (δ (sub (u.coeff k) (scale a (v.coeff k)))) =
      sub (add (d (u.coeff (k+1))) (δ (u.coeff k))) (scale a (add (d (v.coeff (k+1))) (δ (v.coeff k))))
    rw [d.map_sub, d.map_scale, δ.map_sub, δ.map_scale]
    funext t
    simp only [add, sub, scale, Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl

/-- Multiply by H by moving every coefficient one place to the right. -/
def mulH (v : PolynomialCochain word) : PolynomialCochain word where
  coeff
    | 0 => zero
    | k + 1 => v.coeff k
  finite := by
    obtain ⟨cutoff, bounded⟩ := v.finite
    refine ⟨cutoff + 1, ?_⟩
    rintro (_ | k) hk
    · rfl
    · exact bounded k (by omega)

theorem mulH_injective : Function.Injective (mulH (word := word)) := by
  intro u v equal
  apply PolynomialCochain.ext
  funext k
  exact congrArg (fun w : PolynomialCochain word => w.coeff (k+1)) equal

theorem differential_mulH (v : PolynomialCochain word) : differential (mulH v) = mulH (differential v) := by
  apply PolynomialCochain.ext
  funext k
  cases k with
  | zero => exact (ReducedScalars.rationalLinear word).map_zero
  | succ k =>
    cases k with
    | zero =>
      change add (ReducedScalars.rationalLinear word (v.coeff 0)) (rationalReducedCorrection word zero) = _
      rw [(rationalReducedCorrection word).map_zero, RationalFiltration.add_zero]
      rfl
    | succ k => rfl

/-- Discard the positive coefficients of the polynomial. -/
def truncateOne (v : PolynomialCochain word) : ReducedCochain word := v.coeff 0

/-- Discard the coefficients of degree at least two. -/
def truncateTwo (v : PolynomialCochain word) : TruncatedCochain word := (v.coeff 0, v.coeff 1)

theorem truncateOne_chain (v : PolynomialCochain word) :
    truncateOne (differential v) = ReducedScalars.rationalLinear word (truncateOne v) := rfl

theorem truncateTwo_chain (v : PolynomialCochain word) :
    truncateTwo (differential v) = truncatedDifferential word (truncateTwo v) := rfl

theorem truncateTwo_mulH (v : PolynomialCochain word) : truncateTwo (mulH v) = truncatedMulH (truncateTwo v) := rfl

private def dropConstant (v : PolynomialCochain word) : PolynomialCochain word where
  coeff k := v.coeff (k+1)
  finite := by
    obtain ⟨cutoff, bounded⟩ := v.finite
    exact ⟨cutoff, fun k hk => bounded (k+1) (by omega)⟩

/-- The kernel of specialization at H = 0 is the image of multiplication by H. -/
theorem truncateOne_zero_iff (v : PolynomialCochain word) :
    truncateOne v = zero ↔ ∃ w, mulH w = v := by
  constructor
  · intro low
    refine ⟨dropConstant v, PolynomialCochain.ext ?_⟩
    funext k
    cases k with
    | zero => exact low.symm
    | succ k => rfl
  · rintro ⟨w, rfl⟩
    rfl

/-- The kernel of the two-coefficient quotient is the image of
multiplication by `H²`. -/
theorem truncateTwo_zero_iff (v : PolynomialCochain word) :
    truncateTwo v = (zero, zero) ↔ ∃ w, mulH (mulH w) = v := by
  constructor
  · intro low
    refine ⟨dropConstant (dropConstant v), PolynomialCochain.ext ?_⟩
    funext k
    cases k with
    | zero => exact (congrArg Prod.fst low).symm
    | succ k =>
      cases k with
      | zero => exact (congrArg Prod.snd low).symm
      | succ k => rfl
  · rintro ⟨w, rfl⟩
    rfl

private theorem cochain_sub_self_iff {u v : ReducedCochain word} : sub u (scale 1 v) = zero ↔ u = v := by
  constructor
  · intro h
    funext t
    have atT := congrFun h t
    change u t - 1 * v t = 0 at atT
    rw [Rat.one_mul] at atT
    exact Rat.sub_add_cancel.symm.trans (by rw [atT, Rat.zero_add])
  · rintro rfl
    funext t
    simp [sub, scale, zero, Rat.one_mul, Rat.sub_self]

/-- Equality in the concrete two-coefficient quotient is equality
modulo a multiple of `H²`. -/
theorem truncateTwo_eq_iff (u v : PolynomialCochain word) :
    truncateTwo u = truncateTwo v ↔ ∃ w, mulH (mulH w) = subScaled u 1 v := by
  rw [← truncateTwo_zero_iff]
  change (u.coeff 0, u.coeff 1) = (v.coeff 0, v.coeff 1) ↔
    (sub (u.coeff 0) (scale 1 (v.coeff 0)), sub (u.coeff 1) (scale 1 (v.coeff 1))) = (zero, zero)
  simp only [Prod.mk.injEq, cochain_sub_self_iff]

/-- Lift the constant and linear coefficients, setting higher coefficients to zero. -/
def liftTwo (w : TruncatedCochain word) : PolynomialCochain word where
  coeff
    | 0 => w.1
    | 1 => w.2
    | _ + 2 => zero
  finite := by
    refine ⟨2, ?_⟩
    rintro (_ | _ | k) hk
    · omega
    · omega
    · rfl

/-- Lift a reduced cochain as a constant polynomial. -/
def liftOne (u : ReducedCochain word) : PolynomialCochain word := liftTwo (u, zero)

/-- The derivative of the constant lift of a reduced cycle is H
times the constant lift of its correction. -/
theorem differential_liftOne_cycle (u : ReducedCochain word)
    (closed : ReducedScalars.rationalLinear word u = zero) :
    differential (liftOne u) = mulH (liftOne (rationalReducedCorrection word u)) := by
  apply PolynomialCochain.ext
  funext k
  rcases k with _ | _ | k
  · exact closed
  · change add (ReducedScalars.rationalLinear word zero) (rationalReducedCorrection word u) = _
    rw [(ReducedScalars.rationalLinear word).map_zero, cochain_zero_add]
    rfl
  · cases k <;>
      change add (ReducedScalars.rationalLinear word zero) (rationalReducedCorrection word zero) = zero <;>
      rw [(ReducedScalars.rationalLinear word).map_zero, (rationalReducedCorrection word).map_zero,
        RationalFiltration.add_zero]

/-- The derivative of the lift of a truncated cycle starts in degree
two, with the correction of its H coefficient. -/
theorem differential_liftTwo_cycle (u : TruncatedCochain word)
    (closed : truncatedDifferential word u = (zero, zero)) :
    differential (liftTwo u) = mulH (mulH (liftOne (rationalReducedCorrection word u.2))) := by
  apply PolynomialCochain.ext
  funext k
  rcases k with _ | _ | _ | k
  · exact congrArg Prod.fst closed
  · exact congrArg Prod.snd closed
  · change add (ReducedScalars.rationalLinear word zero) (rationalReducedCorrection word u.2) = _
    rw [(ReducedScalars.rationalLinear word).map_zero, cochain_zero_add]
    rfl
  · cases k <;>
      change add (ReducedScalars.rationalLinear word zero) (rationalReducedCorrection word zero) = zero <;>
      rw [(ReducedScalars.rationalLinear word).map_zero, (rationalReducedCorrection word).map_zero,
        RationalFiltration.add_zero]

theorem truncateTwo_surjective : Function.Surjective (truncateTwo (word := word)) :=
  fun u => ⟨liftTwo u, rfl⟩

theorem truncateOne_surjective : Function.Surjective (truncateOne (word := word)) :=
  fun u => ⟨liftOne u, rfl⟩

/-- The two-coefficient quotient maps directly to the signed unreduced
rational cube via the checked change of basis. -/
theorem truncateTwo_unreduced_chain (v : PolynomialCochain word) :
    UnreducedCube.fromTruncated (truncateTwo (differential v)) =
      UnreducedCube.rationalLinear word (UnreducedCube.fromTruncated (truncateTwo v)) := by
  rw [truncateTwo_chain]
  exact (UnreducedCube.fromTruncated_chain _).symm

/-- An H power subtracts two from the quantum degree per exponent. -/
def SupportedIn (degree : Int × Int) (v : PolynomialCochain word) : Prop :=
  ∀ (k : Nat) (s : ConcreteCube.State word), s.bidegree ≠ (degree.1, degree.2 + 2 * (k : Int)) → v.coeff k s = 0

/-- The full polynomial differential raises homological degree by one
and preserves quantum degree. -/
theorem differential_supported {degree : Int × Int} {v : PolynomialCochain word} (support : v.SupportedIn degree) :
    (differential v).SupportedIn (degree.1 + 1, degree.2) := by
  intro k t away
  cases k with
  | zero => exact ReducedScalars.rationalDifferential_supported (support 0) t away
  | succ k =>
    change ReducedScalars.rationalDifferential (v.coeff (k+1)) t +
      rationalReducedCorrection word (v.coeff k) t = 0
    rw [ReducedScalars.rationalDifferential_supported (support (k+1)) t away]
    have shift : (degree.1 + 1, degree.2 + 2 * (k : Int) + 2) =
        (degree.1 + 1, degree.2 + 2 * (↑(k+1) : Int)) := Prod.ext rfl (by omega)
    rw [UnreducedCube.rationalReducedCorrection_supported (support k) t (fun h => away (h.trans shift)), Rat.zero_add]

theorem mulH_supported {degree : Int × Int} {v : PolynomialCochain word} (support : v.SupportedIn degree) :
    (mulH v).SupportedIn (degree.1, degree.2 - 2) := by
  intro k s away
  cases k with
  | zero => rfl
  | succ k =>
    have shift : (degree.1, degree.2 + 2 * (k : Int)) =
        (degree.1, degree.2 - 2 + 2 * (↑(k+1) : Int)) := Prod.ext rfl (by omega)
    exact support k s (fun h => away (h.trans shift))

/-- Dividing a homogeneous H multiple adds two to quantum degree. -/
theorem supported_of_mulH {degree : Int × Int} {v : PolynomialCochain word} (support : (mulH v).SupportedIn degree) :
    v.SupportedIn (degree.1, degree.2 + 2) := by
  intro k s away
  have shift : (degree.1, degree.2 + 2 * (↑(k+1) : Int)) =
      (degree.1, degree.2 + 2 + 2 * (k : Int)) := Prod.ext rfl (by omega)
  exact support (k+1) s (fun h => away (h.trans shift))

/-- A homogeneous reduced cochain has a homogeneous constant lift. -/
theorem liftOne_supported {degree : Int × Int} {u : ReducedCochain word}
    (support : ∀ s, s.bidegree ≠ degree → u s = 0) : (liftOne u).SupportedIn degree := by
  rintro (_ | _ | k) s away
  · apply support s
    simpa using away
  · rfl
  · rfl

/-- Inverting the marked normalization subtracts one from the
quantum degree of the polynomial lift. -/
theorem liftTwo_truncated_supported {degree : Int × Int} {w : TruncatedCochain word}
    (support : UnreducedCube.TruncatedSupportedIn degree w) : (liftTwo w).SupportedIn (degree.1, degree.2 - 1) := by
  obtain ⟨constant, linear⟩ := support
  rintro (_ | _ | k) s away
  · apply constant s
    rw [UnreducedCube.bidegree_eq_shiftMarked]
    intro same
    apply away
    have fst := congrArg (fun p : Int × Int => p.1) same
    have snd := congrArg (fun p : Int × Int => p.2) same
    change s.bidegree.2 + 1 = degree.2 at snd
    exact Prod.ext fst (by omega)
  · apply linear s
    rw [UnreducedCube.bidegree_eq_shiftMarked]
    intro same
    apply away
    have fst := congrArg (fun p : Int × Int => p.1) same
    have snd := congrArg (fun p : Int × Int => p.2) same
    change s.bidegree.2 + -1 = degree.2 at snd
    exact Prod.ext fst (by omega)
  · rfl

/-- Under the marked normalization, the two-coefficient quotient
has the overall quantum shift +1 of the unreduced cube. -/
theorem truncateTwo_unreduced_supported {degree : Int × Int} {v : PolynomialCochain word} (support : v.SupportedIn degree) :
    ∀ t, UnreducedCube.bidegree t ≠ (degree.1, degree.2 + 1) →
      UnreducedCube.fromTruncated (truncateTwo v) t = 0 := by
  apply UnreducedCube.fromTruncated_supported
  constructor
  · intro s away
    apply support 0 s
    intro same
    apply away
    rw [UnreducedCube.bidegree_eq_shiftMarked, same]
    refine Prod.ext rfl ?_
    change degree.2 + 2 * (↑(0 : Nat) : Int) + 1 = degree.2 + 1
    omega
  · intro s away
    apply support 1 s
    intro same
    apply away
    rw [UnreducedCube.bidegree_eq_shiftMarked, same]
    refine Prod.ext rfl ?_
    change degree.2 + 2 * (↑(1 : Nat) : Int) + -1 = degree.2 + 1
    omega

end PolynomialCochain

end Jones.Khovanov.RationalBarNatan
