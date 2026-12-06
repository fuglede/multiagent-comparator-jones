import Proofs.KhovanovRankFiveWidthFourTables
import Proofs.KhovanovRationalFilteredHomology
import Proofs.KhovanovRationalHomologyDimension

/-! A five-generator filtered complex with the positive exceptional
degree table and arbitrarily large two-primary torsion in one cut. -/

namespace Jones.Khovanov.RankFiveFilteredExample

open UnreducedCube (parity parity_add parity_mul)
open RationalFiltration (Linear)
open RationalHomology.Complex (HasRank)

inductive Generator where
  | a | b | c | d | e
  deriving DecidableEq

open Generator

def degree : Generator → Int × Int
  | a => (0,0)
  | b => (0,2)
  | c => (1,2)
  | d => (1,6)
  | e => (2,6)

abbrev quantum (t : Generator) : Int := (degree t).2

def generators : List Generator := [b,a,d,c,e]

theorem degree_table : generators.map degree = Reduction.positiveAmbiguousWidthFourTable := rfl

theorem diagonal_bounds (t : Generator) :
    0 ≤ quantum t - 2 * (degree t).1 ∧ quantum t - 2 * (degree t).1 ≤ 4 := by
  cases t <;> decide

theorem generators_complete (t : Generator) : t ∈ generators := by cases t <;> decide

theorem generators_nodup : generators.Nodup := by decide +kernel

theorem unit_euler (q : Int) :
    rankEulerCoefficient (generators.map degree) q = if q = 0 then 1 else 0 := by
  by_cases zero : q = 0
  · subst q
    decide +kernel
  · by_cases two : q = 2
    · subst q
      decide +kernel
    · by_cases six : q = 6
      · subst q
        decide +kernel
      · simp [generators, degree, rankEulerCoefficient, parityRank, zero,
          Ne.symm zero, Ne.symm two, Ne.symm six, beq_iff_eq]

/-- The parameter `h` has quantum weight minus two in the basis grading.
The three possible entries have quantum increases six, four, and four. -/
def differential (m h : Int) (v : Generator → Int) : Generator → Int
  | d => h^3 * v a + m * h^2 * v b
  | e => h^2 * v c
  | _ => 0

theorem differential_square (m h : Int) (v : Generator → Int) :
    differential m h (differential m h v) = fun _ => 0 := by
  funext t
  cases t <;> simp [differential]

theorem ordinary_zero (m : Int) (v : Generator → Int) : differential m 0 v = fun _ => 0 := by
  funext t
  cases t <;> simp [differential]

theorem differential_graded (m h : Int) (v : Generator → Int) (i : Int)
    (support : ∀ t, (degree t).1 ≠ i → v t = 0) :
    ∀ t, (degree t).1 ≠ i + 1 → differential m h v t = 0 := by
  intro t off
  cases t
  case d =>
    have h₀ : i ≠ 0 := by intro eq; apply off; rw [eq]; rfl
    simp [differential, support a (Ne.symm h₀), support b (Ne.symm h₀)]
  case e =>
    have h₁ : i ≠ 1 := by intro eq; apply off; rw [eq]; rfl
    simp [differential, support c (Ne.symm h₁)]
  all_goals rfl

theorem differential_raises_four (m h q : Int) (v : Generator → Int)
    (support : ∀ t, quantum t < q → v t = 0) :
    ∀ t, quantum t < q + 4 → differential m h v t = 0 := by
  intro t below
  cases t
  case d =>
    change 6 < q + 4 at below
    simp [differential, support a (by change 0 < q; omega), support b (by change 2 < q; omega)]
  case e =>
    change 6 < q + 4 at below
    simp [differential, support c (by change 2 < q; omega)]
  all_goals rfl

def preimage {R : Type} [OfNat R 0] (v : Generator → R) : Generator → R
  | a => v d
  | c => v e
  | _ => 0

theorem integral_boundary_iff (m : Int) (v : Generator → Int) :
    (∃ w, differential m 1 w = v) ↔ v a = 0 ∧ v b = 0 ∧ v c = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨va,vb,vc⟩
    refine ⟨preimage v,?_⟩
    funext t
    cases t <;> simp [preimage, differential, va, vb, vc]

theorem saturated_at_two (m : Int) : IntegralRank.SaturatedAtTwo (differential m 1) := by
  intro v w twice
  have vanish (t : Generator) (off : differential m 1 w t = 0) : v t = 0 := by
    have eq := congrFun twice t
    change differential m 1 w t = 2 * v t at eq
    omega
  exact (integral_boundary_iff m v).mpr ⟨vanish a rfl, vanish b rfl, vanish c rfl⟩

def targetMultiple (n : Int) : Generator → Int
  | d => n
  | _ => 0

/-- At cutoff two the boundary multiples of the closed generator `d`
are precisely the multiples of `m`. In particular choosing `m = 2^k`
gives exact order `2^k` in the upper subcomplex. -/
theorem upper_boundary_iff (m n : Int) :
    (∃ w, (∀ t, quantum t < 2 → w t = 0) ∧ differential m 1 w = targetMultiple n) ↔ m ∣ n := by
  constructor
  · rintro ⟨w,high,boundary⟩
    refine ⟨w b,?_⟩
    have atD := congrFun boundary d
    simpa [differential, targetMultiple, high a (by decide : quantum a < 2)] using atD.symm
  · rintro ⟨r,rfl⟩
    let w : Generator → Int := fun t => if t = b then r else 0
    refine ⟨w,?_,?_⟩
    · intro t below
      exact ite_eq_right (fun eq => by subst t; cases (by decide : ¬ quantum b < 2) below)
    · funext t
      cases t <;> simp [w, differential, targetMultiple]

theorem target_closed (m n : Int) : differential m 1 (targetMultiple n) = fun _ => 0 := by
  funext t
  cases t <;> simp [differential, targetMultiple]

/-- The full integral canonical cycle is primitive and reduces to
the binary generator when the coefficient `m` is even. -/
def integralCanonical (m : Int) : Generator → Int
  | a => -m
  | b => 1
  | _ => 0

theorem integral_canonical_closed (m : Int) : differential m 1 (integralCanonical m) = fun _ => 0 := by
  funext t
  cases t <;> simp [differential, integralCanonical] <;> omega

def binaryDifferential (v : Generator → Bool) : Generator → Bool
  | d => v a
  | e => v c
  | _ => false

def binary : Pivot.Complex Generator where
  d := binaryDifferential
  map_zero := by funext t; cases t <;> rfl
  map_add u v := by funext t; cases t <;> rfl
  square_zero v := by funext t; cases t <;> rfl

theorem binary_compatible (m : Int) (even : parity m = false) (v : Generator → Int) :
    (fun t => parity (differential m 1 v t)) = binary.d (fun t => parity (v t)) := by
  funext t
  cases t <;> simp [differential, binary, binaryDifferential, parity_add, parity_mul, even]
  all_goals rfl

def binaryGenerator : binary.Cycle := ⟨Pivot.basis b, by funext t; cases t <;> rfl⟩

theorem integral_canonical_modTwo (m : Int) (even : parity m = false) :
    (fun t => parity (integralCanonical m t)) = binaryGenerator.val := by
  have negEven : parity (-m) = false := by
    have eq : -m = (-1 : Int) * m := by omega
    rw [eq, parity_mul, even, Bool.and_false]
  funext t
  cases t <;> first | exact negEven | rfl

private def binaryPreimage (v : Generator → Bool) : Generator → Bool
  | a => v d
  | c => v e
  | _ => false

private theorem binary_classes_eq_iff (u v : binary.Cycle) :
    (Quotient.mk _ u : binary.Homology) = Quotient.mk _ v ↔ u.val b = v.val b := by
  constructor
  · intro eq
    have relation : binary.homologous u v := Quotient.exact eq
    obtain ⟨w,hw⟩ := relation
    have atB := congrFun hw b
    change false = (u.val b ^^ v.val b) at atB
    generalize u.val b = uB at atB ⊢
    generalize v.val b = vB at atB ⊢
    cases uB <;> cases vB <;> trivial
  · intro atB
    apply Quotient.sound
    have uA : u.val a = false := congrFun u.property d
    have vA : v.val a = false := congrFun v.property d
    have uC : u.val c = false := congrFun u.property e
    have vC : v.val c = false := congrFun v.property e
    refine ⟨binaryPreimage (Pivot.add u.val v.val),?_⟩
    funext t
    cases t <;> simp [binary, binaryDifferential, binaryPreimage, Pivot.add, uA, vA, uC, vC, atB]

theorem binary_class_zero_or_generator (x : binary.Homology) :
    x = binary.zeroClass ∨ x = Quotient.mk _ binaryGenerator := by
  refine Quotient.inductionOn x fun z => ?_
  cases hz : z.val b
  · exact .inl ((binary_classes_eq_iff _ _).mpr hz)
  · exact .inr ((binary_classes_eq_iff _ _).mpr hz)

theorem binary_generator_nonzero :
    (Quotient.mk _ binaryGenerator : binary.Homology) ≠ binary.zeroClass := by
  intro eq
  have bad := (binary_classes_eq_iff _ _).mp eq
  contradiction

theorem binary_level (q : Int) :
    binary.classAbove quantum q (Quotient.mk _ binaryGenerator) ↔ q ≤ 2 := by
  constructor
  · rintro ⟨z,high,rep⟩
    have atB : z.val b = true := (binary_classes_eq_iff _ _).mp rep
    exact Int.le_of_not_gt fun below => Bool.false_ne_true ((high b below).symm.trans atB)
  · intro h
    exact ⟨binaryGenerator, fun t below => Pivot.basis_above quantum b t (by
      have : quantum t < quantum b := by change quantum t < 2; omega
      exact this), rfl⟩

def rationalDifferential (m : Rat) (v : Generator → Rat) : Generator → Rat
  | d => v a + m * v b
  | e => v c
  | _ => 0

def rationalLinear (m : Rat) : Linear Generator where
  map := rationalDifferential m
  map_add u v := by
    funext t
    cases t <;> simp [rationalDifferential, RationalFiltration.add, Rat.mul_add, Rat.add_assoc,
      Rat.add_left_comm, Rat.zero_add]
  map_scale r v := by
    funext t
    cases t <;> simp [rationalDifferential, RationalFiltration.scale, Rat.mul_add, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.mul_comm m r, Rat.mul_assoc]

private theorem rational_square (m : Rat) (v : Generator → Rat) :
    rationalLinear m (rationalLinear m v) = RationalFiltration.zero := by
  funext t
  cases t <;> simp [rationalLinear, rationalDifferential, RationalFiltration.zero, Rat.mul_zero, Rat.zero_add]

abbrev rational (m : Rat) := RationalBarNatan.ofLinear (rationalLinear m) (rational_square m)

theorem rational_compatible (m : Int) (v : Generator → Int) :
    (fun t => (differential m 1 v t : Rat)) = rationalLinear (m : Rat) (fun t => (v t : Rat)) := by
  funext t
  cases t <;> simp [differential, rationalDifferential, rationalLinear, Rat.intCast_mul, Rat.intCast_add]

private def rationalRepresentative (m r : Rat) : Generator → Rat
  | a => -(m * r)
  | b => r
  | _ => 0

def rationalCycle (m r : Rat) : (rational m).Cycle :=
  ⟨rationalRepresentative m r, by
    funext t
    change rationalDifferential m (rationalRepresentative m r) t = 0
    cases t <;> simp [rationalDifferential, rationalRepresentative, Rat.neg_add_cancel]⟩

private theorem rational_cycle_coordinates (m : Rat) (v : (rational m).Cycle) :
    v.val a = -(m * v.val b) ∧ v.val c = 0 := by
  have atD := congrFun v.property d
  change v.val a + m * v.val b = 0 at atD
  have atC : v.val c = 0 := congrFun v.property e
  refine ⟨?_,atC⟩
  simpa only [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] using
    congrArg (fun r : Rat => r + -(m * v.val b)) atD

private theorem rational_classes_eq_iff (m : Rat) (u v : (rational m).Cycle) :
    (rational m).classOf u = (rational m).classOf v ↔ u.val b = v.val b := by
  let C := rational m
  rw [C.classOf_eq_iff]
  constructor
  · rintro ⟨w,hw⟩
    have atB := congrFun hw b
    change (0 : Rat) = u.val b - 1 * v.val b at atB
    rw [Rat.one_mul] at atB
    simpa only [Rat.sub_add_cancel, Rat.zero_add] using congrArg (· + v.val b) atB.symm
  · intro same
    obtain ⟨ua,uc⟩ := rational_cycle_coordinates m u
    obtain ⟨va,vc⟩ := rational_cycle_coordinates m v
    refine ⟨preimage (fun t => u.val t - v.val t),?_⟩
    funext t
    change rationalDifferential m (preimage (fun t => u.val t - v.val t)) t = u.val t - 1 * v.val t
    rw [Rat.one_mul]
    cases t <;> simp [preimage, rationalDifferential, Rat.mul_zero, ua, va, uc, vc, same, Rat.sub_self, Rat.add_zero]

/-- At H = 1 the rational complex has exactly one homology generator. -/
theorem rational_hasRank_one (m : Rat) : (rational m).HasRank 1 := by
  let C := rational m
  let read (x : C.Homology) : Fin 1 → Rat := fun _ => Quotient.lift (fun z : C.Cycle => z.val b)
    (fun _ _ h => (rational_classes_eq_iff m _ _).mp (Quotient.sound h)) x
  refine ⟨⟨read,?_,?_,?_⟩⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun u v eq => ?_
    exact (rational_classes_eq_iff m u v).mpr (congrFun eq 0)
  · intro f
    refine ⟨C.classOf (rationalCycle m (f 0)), funext fun i => ?_⟩
    have only : i = 0 := Fin.ext (by have := i.isLt; omega)
    change f 0 = f i
    exact congrArg f only.symm
  · intro x r y i
    refine Quotient.inductionOn₂ x y fun u v => ?_
    rfl

/-- A nonzero rational coefficient on the second arrow forces level
zero, while the binary level is two when that coefficient is even. -/
theorem rational_level (m : Rat) (nonzero : m ≠ 0) (q : Int) :
    (rational m).HasNonzeroClassAbove quantum q ↔ q ≤ 0 := by
  let C := rational m
  constructor
  · rintro ⟨z,high,nontrivial⟩
    apply Classical.byContradiction
    intro gt
    have aZero : z.val a = 0 := high a (by change 0 < q; omega)
    have atD := congrFun z.property d
    change z.val a + m * z.val b = 0 at atD
    rw [aZero, Rat.zero_add] at atD
    have bZero := (Rat.mul_eq_zero.mp atD).resolve_left nonzero
    exact nontrivial ((rational_classes_eq_iff m _ _).mpr bZero)
  · intro h
    refine ⟨rationalCycle m 1, ?_, ?_⟩
    · intro t below
      have nonnegative : 0 ≤ quantum t := by cases t <;> decide
      omega
    · intro eq
      have bad := (rational_classes_eq_iff m _ _).mp eq
      exact (by decide : (1 : Rat) ≠ 0) bad

/-- The order of the class in the cut can have any positive two-adic
exponent, with the same two distinct filtration levels. -/
theorem power_of_two_family (k : Nat) :
    let m : Int := 2 ^ (k + 1)
    IntegralRank.SaturatedAtTwo (differential m 1) ∧
      (∀ q, binary.classAbove quantum q (Quotient.mk _ binaryGenerator) ↔ q ≤ 2) ∧
      (∀ q, (rational (m : Rat)).HasNonzeroClassAbove quantum q ↔ q ≤ 0) ∧
      (∀ n, (∃ w, (∀ t, quantum t < 2 → w t = 0) ∧ differential m 1 w = targetMultiple n) ↔ m ∣ n) := by
  dsimp only
  refine ⟨saturated_at_two _,binary_level,?_,upper_boundary_iff _⟩
  apply rational_level
  intro zero
  have intZero : (2 : Int) ^ (k + 1) = 0 := Rat.intCast_inj.mp (zero.trans Rat.intCast_zero.symm)
  exact (Int.pow_ne_zero (by decide : (2 : Int) ≠ 0)) intZero

theorem power_of_two_even (k : Nat) : parity ((2 : Int) ^ (k + 1)) = false := by
  rw [Int.pow_succ, parity_mul]
  cases parity ((2 : Int) ^ k) <;> decide

end Jones.Khovanov.RankFiveFilteredExample
