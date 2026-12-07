import Proofs.KhovanovTangleModuleRank

/-! Polynomial coordinates for an arbitrary number of free and cyclic
H-power summands. The one-free-summand case recovers the tangle model. -/

namespace Jones.Khovanov.RationalFiltration

/-- Coefficients in a direct sum of free and cyclic rational H-modules. -/
@[ext] structure PolynomialSummands (r : Nat) {m : Nat} (powers : Fin m → Nat) where
  freeCoeff : Nat → Fin r → Rat
  torsionCoeff : (i : Fin m) → Fin (powers i) → Rat
  freeFinite : ∃ cutoff, ∀ k ≥ cutoff, ∀ i, freeCoeff k i = 0

namespace PolynomialSummands

variable {r m : Nat} {powers : Fin m → Nat}

def subScaled (u : PolynomialSummands r powers) (a : Rat) (v : PolynomialSummands r powers) :
    PolynomialSummands r powers where
  freeCoeff k i := u.freeCoeff k i - a * v.freeCoeff k i
  torsionCoeff i k := u.torsionCoeff i k - a * v.torsionCoeff i k
  freeFinite := by
    obtain ⟨ku, hu⟩ := u.freeFinite
    obtain ⟨kv, hv⟩ := v.freeFinite
    refine ⟨max ku kv, fun k hk i => ?_⟩
    rw [hu k (by omega) i, hv k (by omega) i, Rat.mul_zero, Rat.sub_self]

/-- Multiplication by H on the coefficients of a single cyclic summand. -/
def cyclicShift {g : Nat} (v : Fin g → Rat) (k : Fin g) : Rat :=
  if k.val = 0 then 0 else v ⟨k.val - 1, by omega⟩

def mulH (u : PolynomialSummands r powers) : PolynomialSummands r powers where
  freeCoeff
    | 0, _ => 0
    | k + 1, i => u.freeCoeff k i
  torsionCoeff i := cyclicShift (u.torsionCoeff i)
  freeFinite := by
    obtain ⟨cutoff, bounded⟩ := u.freeFinite
    refine ⟨cutoff + 1, ?_⟩
    rintro (_ | k) hk i
    · omega
    · exact bounded k (by omega) i

def prependPowers (g : Nat) (powers : Fin m → Nat) : Fin (m + 1) → Nat :=
  Fin.cases g powers

def prepend (u : PolynomialSummands r powers) {g : Nat} (v : Fin g → Rat) :
    PolynomialSummands r (prependPowers g powers) where
  freeCoeff := u.freeCoeff
  torsionCoeff := Fin.cases (motive := fun i => Fin (prependPowers g powers i) → Rat)
    v
    u.torsionCoeff
  freeFinite := u.freeFinite

private def removeFirst (z : PolynomialSummands r (prependPowers g powers)) :
    PolynomialSummands r powers × (Fin g → Rat) :=
  (⟨z.freeCoeff, fun i => z.torsionCoeff i.succ, z.freeFinite⟩,
    z.torsionCoeff 0)

private theorem removeFirst_prepend (u : PolynomialSummands r powers) (v : Fin g → Rat) :
    removeFirst (u.prepend v) = (u, v) := by
  refine Prod.ext (PolynomialSummands.ext rfl ?_) ?_
  · funext i
    rfl
  · rfl

theorem prepend_injective (g : Nat) :
    Function.Injective (fun z : PolynomialSummands r powers × (Fin g → Rat) => z.1.prepend z.2) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ same
  exact (removeFirst_prepend u v).symm.trans ((congrArg removeFirst same).trans (removeFirst_prepend u' v'))

theorem prepend_surjective (g : Nat) :
    Function.Surjective (fun z : PolynomialSummands r powers × (Fin g → Rat) => z.1.prepend z.2) := by
  intro z
  refine ⟨removeFirst z, PolynomialSummands.ext rfl ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem prepend_subScaled (u v : PolynomialSummands r powers) (a : Rat) (c b : Fin g → Rat) :
    (u.subScaled a v).prepend (fun k => c k - a * b k) = (u.prepend c).subScaled a (v.prepend b) := by
  refine PolynomialSummands.ext rfl ?_
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem prepend_mulH (u : PolynomialSummands r powers) (v : Fin g → Rat) :
    u.mulH.prepend (cyclicShift v) = (u.prepend v).mulH := by
  refine PolynomialSummands.ext rfl ?_
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Express one free summand in the coordinates used by the rank formulas. -/
def toTangle (u : PolynomialSummands 1 powers) : TangleModule.Element powers where
  coeff
    | .inl k => u.freeCoeff k 0
    | .inr (i,k) => if h : k < powers i then u.torsionCoeff i ⟨k,h⟩ else 0
  freeSupport := by
    obtain ⟨cutoff, hu⟩ := u.freeFinite
    exact ⟨cutoff, fun k hk => hu k hk 0⟩
  torsionSupport i k hk := dite_eq_right (by omega)

private def fromTangle (u : TangleModule.Element powers) : PolynomialSummands 1 powers where
  freeCoeff k _ := u.coeff (.inl k)
  torsionCoeff i k := u.coeff (.inr (i,k))
  freeFinite := by
    obtain ⟨cutoff, hu⟩ := u.freeSupport
    exact ⟨cutoff, fun k hk _ => hu k hk⟩

theorem toTangle_injective : Function.Injective (toTangle (powers := powers)) := by
  intro u v same
  apply PolynomialSummands.ext
  · funext k i
    have eq : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [eq]
    exact congrArg (fun z : TangleModule.Element powers => z.coeff (.inl k)) same
  · funext i k
    have atK := congrArg (fun z : TangleModule.Element powers => z.coeff (.inr (i, k))) same
    simpa [toTangle, k.isLt] using atK

theorem toTangle_surjective : Function.Surjective (toTangle (powers := powers)) := by
  intro u
  refine ⟨fromTangle u, ?_⟩
  ext s
  rcases s with k | ⟨i,k⟩
  · rfl
  · by_cases kept : k < powers i
    · simp [toTangle, fromTangle, kept]
    · simp [toTangle, kept, u.torsionSupport i k (by omega)]

theorem toTangle_subScaled (u v : PolynomialSummands 1 powers) (a : Rat) :
    (u.subScaled a v).toTangle = TangleModule.subScaled u.toTangle a v.toTangle := by
  ext s
  rcases s with k | ⟨i,k⟩
  · rfl
  · by_cases kept : k < powers i <;> simp [toTangle, subScaled, TangleModule.subScaled, kept, Rat.mul_zero, Rat.sub_self]

theorem toTangle_mulH (u : PolynomialSummands 1 powers) :
    u.mulH.toTangle = TangleModule.mulH u.toTangle := by
  ext s
  rcases s with (_ | k) | ⟨i, _ | k⟩
  · rfl
  · rfl
  · simp [toTangle, mulH, TangleModule.mulH, cyclicShift]
  · by_cases kept : k + 1 < powers i
    · have earlier : k < powers i := by omega
      simp [toTangle, mulH, TangleModule.mulH, cyclicShift, kept, earlier]
    · simp [toTangle, mulH, TangleModule.mulH, kept]

end PolynomialSummands

end Jones.Khovanov.RationalFiltration
