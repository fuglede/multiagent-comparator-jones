import Proofs.KhovanovRationalHomologySplit
import Proofs.KhovanovGradedRationalContraction

/-! Compare finite rational coordinate counts using the checked
integer independence bound after clearing denominators. -/

namespace Jones.Khovanov.RationalFiltration

open IntegralRank (rationalCombination IndependentRationalCycles)

theorem rationalCombination_standard {n : Nat} (c : Fin n → Rat) :
    rationalCombination (fun i => basisVector i) c = c :=
  ((Linear.identity (Fin n)).by_columns (List.finRange n) List.mem_finRange (List.nodup_finRange _) c).symm

/-- A rational linear injection between finite coordinate spaces cannot
lower the size of the coordinate set. -/
theorem Linear.fin_le_of_injective {m n : Nat} (f : Linear (Fin m) (Fin n))
    (hf : Function.Injective f) : m ≤ n := by
  let cycles (i : Fin m) := f (basisVector i)
  have independent : IndependentRationalCycles (fun (_ : Fin n → Rat) (_ : Fin n) => 0) cycles := by
    refine ⟨fun _ => rfl, fun c _ relation => hf ?_⟩
    change f c = f zero
    rw [← rationalCombination_standard c, f.rationalCombination, f.map_zero]
    exact relation.symm
  obtain ⟨integral, lifts⟩ := IntegralRank.independentCycles_of_rational
    (List.finRange n) List.mem_finRange (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => funext (fun _ => Rat.intCast_zero))
    (fun a _ => funext (fun _ => (Rat.mul_zero a).symm)) cycles independent
  have dimension := IntegralRank.integralIndependent_length_le (List.finRange n) integral
    (fun _ j outside => (outside (List.mem_finRange j)).elim)
    (fun c relation => lifts.2 c (fun _ => 0) relation.symm)
  simpa only [List.length_finRange] using dimension

/-- A map preserving all combinations of the form u − a • v is linear. -/
def Linear.ofSubScaled {α β : Type} (f : Cochain α → Cochain β)
    (compatible : ∀ u a v, f (sub u (scale a v)) = sub (f u) (scale a (f v))) : Linear α β := by
  have atZero : f zero = zero := by
    have same := compatible zero 1 zero
    have vanishes {γ : Type} (u : Cochain γ) : sub u (scale 1 u) = zero := by
      funext i
      simp [sub, scale, zero, Rat.one_mul, Rat.sub_self]
    rwa [vanishes, vanishes] at same
  refine ⟨f, ?_, ?_⟩
  · intro u v
    have addForm {γ : Type} (u v : Cochain γ) : sub u (scale (-1) v) = add u v :=
      funext fun i => by simp [sub, scale, add, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
    simpa only [addForm] using compatible u (-1) v
  · intro a v
    have scaleForm {γ : Type} (v : Cochain γ) : sub zero (scale (-a) v) = scale a v :=
      funext fun i => by simp [sub, scale, zero, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]
    simpa only [atZero, scaleForm] using compatible zero (-a) v

end Jones.Khovanov.RationalFiltration

namespace Jones.Khovanov.RationalHomology.LinearCoordinates

open RationalFiltration (Linear)

variable {V : Type} {combine : V → Rat → V → V} {m n : Nat}

private theorem finSize_le (first : LinearCoordinates V (Fin m) combine)
    (second : LinearCoordinates V (Fin n) combine) : m ≤ n := by
  let transition (f : Fin m → Rat) := second.read (first.write f)
  have compatible (u : Fin m → Rat) (a : Rat) (v : Fin m → Rat) :
      transition (fun i => u i - a * v i) = fun j => transition u j - a * transition v j := by
    funext j
    change second.read (first.write (fun i => u i - a * v i)) j = _
    rw [first.write_combine, second.read_combine]
  let f := Linear.ofSubScaled transition compatible
  apply f.fin_le_of_injective
  intro u v same
  calc
    u = first.read (first.write u) := (first.read_write _).symm
    _ = first.read (first.write v) := congrArg first.read (second.injective same)
    _ = v := first.read_write _

/-- Finite coordinate counts agree when they describe the same
rational homology or vector space. -/
theorem finSize_eq (first : LinearCoordinates V (Fin m) combine)
    (second : LinearCoordinates V (Fin n) combine) : m = n :=
  Nat.le_antisymm (first.finSize_le second) (second.finSize_le first)

end Jones.Khovanov.RationalHomology.LinearCoordinates

namespace Jones.Khovanov.RationalHomology

open RationalFiltration (Linear basisVector rationalCombination_standard)

namespace LinearCoordinates

variable {C : Complex} {n : Nat}

/-- A finite rational coordinate system gives cycles representing its standard basis. -/
theorem exists_cycle_lifts (coords : LinearCoordinates C.Homology (Fin n) C.combineClasses) :
    ∃ cycles : Fin n → C.Cycle, ∀ i, coords.read (C.classOf (cycles i)) = basisVector i := by
  have lift (i : Fin n) : ∃ z : C.Cycle, coords.read (C.classOf z) = basisVector i := by
    obtain ⟨h, reads⟩ := coords.surjective (basisVector i)
    revert reads
    exact Quotient.inductionOn h (fun z hz => ⟨z,hz⟩)
  exact ⟨fun i => Classical.choose (lift i), fun i => Classical.choose_spec (lift i)⟩

theorem read_zeroClass (coords : LinearCoordinates C.Homology (Fin n) C.combineClasses) :
    coords.read C.zeroClass = fun _ => 0 := by
  funext i
  have zero := coords.read_combine C.zeroClass 1 C.zeroClass i
  simpa [Rat.one_mul, Rat.sub_self] using zero

theorem read_weightedCycles_lifts (coords : LinearCoordinates C.Homology (Fin n) C.combineClasses)
    {cycles : Fin n → C.Cycle} (lift : ∀ i, coords.read (C.classOf (cycles i)) = basisVector i) (f : Fin n → Rat) :
    coords.read (C.classOf (C.weightedCycles cycles f (List.finRange n))) = f := by
  funext i
  rw [C.weightedCycles_read cycles coords.read coords.read_combine, show
    ((List.finRange n).map (fun j => f j * coords.read (C.classOf (cycles j)) i)).sum =
      IntegralRank.rationalCombination (fun j => basisVector j) f i by simp [IntegralRank.rationalCombination, lift],
    rationalCombination_standard]

/-- The basis read by a finite coordinate system has independent
cycle representatives in the faithful coefficients of the complex. -/
theorem exists_independent_cycles (coords : LinearCoordinates C.Homology (Fin n) C.combineClasses) :
    ∃ cycles : Fin n → C.Cycle, ∀ c w,
      (∀ t, C.coeff (C.d w) t =
        ((List.finRange n).map (fun i => c i * C.coeff (cycles i).val t)).sum) →
      c = fun _ => 0 := by
  obtain ⟨cycles, lift⟩ := coords.exists_cycle_lifts
  refine ⟨cycles, fun c w relation => ?_⟩
  let z := C.weightedCycles cycles c (List.finRange n)
  have boundary : C.d w = z.val := by
    apply C.coeff_injective
    funext t
    exact (relation t).trans (C.coeff_weightedCycles cycles c (List.finRange n) t).symm
  have zero := (C.classOf_eq_zero_iff z).mpr ⟨w,boundary⟩
  rw [← coords.read_weightedCycles_lifts lift c, zero, coords.read_zeroClass]

/-- Independent cycle classes bound the number of rational coordinates from below. -/
theorem finSize_ge_of_independent (coords : LinearCoordinates C.Homology (Fin n) C.combineClasses)
    {m : Nat} (cycles : Fin m → C.Cycle)
    (independent : ∀ c w, C.d w = (C.weightedCycles cycles c (List.finRange m)).val → c = fun _ => 0) : m ≤ n := by
  let read (f : Fin m → Rat) := coords.read (C.classOf (C.weightedCycles cycles f (List.finRange m)))
  have read_combine (u : Fin m → Rat) (a : Rat) (v : Fin m → Rat) :
      read (fun i => u i - a * v i) = fun j => read u j - a * read v j := by
    funext j
    unfold read
    rw [C.weightedCycles_combine, ← C.combineClasses_classOf, coords.read_combine]
  let linear := Linear.ofSubScaled read read_combine
  apply linear.fin_le_of_injective
  intro u v eq
  have same := coords.injective eq
  have zero := (C.class_sub_eq_zero_iff _ _).mpr same
  rw [C.combineClasses_classOf, ← C.weightedCycles_combine] at zero
  obtain ⟨w, hw⟩ := (C.classOf_eq_zero_iff _).mp zero
  have sub := independent (fun i => u i - 1 * v i) w hw
  funext i
  have atI := congrFun sub i
  change u i - 1 * v i = 0 at atI
  rw [Rat.one_mul] at atI
  exact Rat.sub_add_cancel.symm.trans (by rw [atI, Rat.zero_add])

end LinearCoordinates

end Jones.Khovanov.RationalHomology

namespace Jones.Khovanov.RationalHomology.Complex

/-- Finite rank of the rational homology of a complex. -/
abbrev HasRank (C : Complex) (r : Nat) := Nonempty (LinearCoordinates C.Homology (Fin r) C.combineClasses)

theorem rank_eq {C : Complex} {r s : Nat} (first : C.HasRank r) (second : C.HasRank s) : r = s :=
  first.elim (fun a => second.elim (fun b => a.finSize_eq b))

end Jones.Khovanov.RationalHomology.Complex
