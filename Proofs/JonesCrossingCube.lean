import Proofs.JonesCrossingSkein
import Proofs.JonesFirstMomentAtOne

/-!
# Exact Jones constraints on a cube of crossing switches

Each variable crossing has two sign choices. If every choice gives
the same Jones polynomial, smoothing the variable crossings multiplies
that polynomial by one bracket loop factor per crossing. When one
corner is unknown, the smoothed polynomial tests that corner exactly.
-/

namespace Jones.CrossingCube

open CoxeterBraid ExactEvaluator SparseLaurent

inductive Entry (n : Nat) where
  | fixed (crossing : Crossing n)
  | switchable (index : Fin n)

abbrev Pattern (n : Nat) := List (Entry n)

def signings : Pattern n → List (BraidWord n)
  | [] => [[]]
  | .fixed c :: rest => (signings rest).map (c :: ·)
  | .switchable i :: rest => (signings rest).map (⟨i,.positive⟩ :: ·) ++
      (signings rest).map (⟨i,.negative⟩ :: ·)

def smoothAll : Pattern n → BraidWord n
  | [] => []
  | .fixed c :: rest => c :: smoothAll rest
  | .switchable _ :: rest => smoothAll rest

def variableCount : Pattern n → Nat
  | [] => 0
  | .fixed _ :: rest => variableCount rest
  | .switchable _ :: rest => variableCount rest + 1

def multiplyLoop (f : Int → Int) (e : Int) : Int := -f (e-2) - f (e+2)

def multiplyLoopPower : Nat → (Int → Int) → Int → Int
  | 0, f => f
  | k+1, f => multiplyLoop (multiplyLoopPower k f)

theorem multiplyLoopPower_one (k : Nat) : multiplyLoopPower k oneCoefficient = loopPowerCoefficient k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [multiplyLoopPower, ih]
    rfl

private theorem positive_iff_smooth (front back : BraidWord n) (i : Fin n) (f : Int → Int)
    (known : jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ = f) :
    jonesCoefficient ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ = f ↔
      jonesCoefficient ⟨n,front ++ back⟩ = multiplyLoop f := by
  rw [← known, jonesCoefficient_switch_eq_iff]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

private theorem negative_iff_smooth (front back : BraidWord n) (i : Fin n) (f : Int → Int)
    (known : jonesCoefficient ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ = f) :
    jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ = f ↔
      jonesCoefficient ⟨n,front ++ back⟩ = multiplyLoop f := by
  constructor
  · intro negative
    exact (positive_iff_smooth front back i f negative).mp known
  · intro smooth
    funext e
    have skein := jonesCoefficient_skein front back i (e-4)
    rw [known, smooth] at skein
    simp only [multiplyLoop,show e-4+4 = e by omega,show e-4+2-2 = e-4 by omega,
      show e-4+2+2 = e by omega,show e-4-2-2 = e-8 by omega,show e-4-2+2 = e-4 by omega,
      show e-4-4 = e-8 by omega] at skein
    omega

private theorem sign_iff_smooth (front back : BraidWord n) (i : Fin n) (s : Sign) (f : Int → Int)
    (known : jonesCoefficient ⟨n,front ++ ⟨i,s.flip⟩ :: back⟩ = f) :
    jonesCoefficient ⟨n,front ++ ⟨i,s⟩ :: back⟩ = f ↔
      jonesCoefficient ⟨n,front ++ back⟩ = multiplyLoop f := by
  cases s
  · exact positive_iff_smooth front back i f known
  · exact negative_iff_smooth front back i f known

private theorem signed_cons_mem (i : Fin n) (s : Sign) {rest : Pattern n} {w : BraidWord n}
    (member : w ∈ signings rest) : ⟨i,s⟩ :: w ∈ signings (.switchable i :: rest) := by
  cases s
  · exact List.mem_append_left _ (List.mem_map_of_mem member)
  · exact List.mem_append_right _ (List.mem_map_of_mem member)

private theorem exists_signed_cons_of_mem {i : Fin n} {rest : Pattern n} {w : BraidWord n}
    (member : w ∈ signings (.switchable i :: rest)) :
    ∃ (s : Sign) (tail : BraidWord n), tail ∈ signings rest ∧ (⟨i,s⟩ :: tail) = w := by
  rcases List.mem_append.mp member with plusMem | minusMem
  · obtain ⟨tail,tailMem,equal⟩ := List.mem_map.mp plusMem
    exact ⟨.positive,tail,tailMem,equal⟩
  · obtain ⟨tail,tailMem,equal⟩ := List.mem_map.mp minusMem
    exact ⟨.negative,tail,tailMem,equal⟩

/-- Smooth the variable crossings in a pattern whose signings all have
the same Jones polynomial. Each smoothing contributes one loop factor. -/
theorem smoothAll_eq_of_constant (front : BraidWord n) (pattern : Pattern n) (f : Int → Int)
    (constant : ∀ w ∈ signings pattern, jonesCoefficient ⟨n,front ++ w⟩ = f) :
    jonesCoefficient ⟨n,front ++ smoothAll pattern⟩ = multiplyLoopPower (variableCount pattern) f := by
  induction pattern generalizing front with
  | nil => exact constant [] (by simp [signings])
  | cons entry rest ih =>
    cases entry with
    | fixed c =>
      have tail := ih (front ++ [c]) (by
        intro w member
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          constant (c :: w) (List.mem_map_of_mem member))
      simpa only [smoothAll, variableCount, List.append_assoc, List.cons_append, List.nil_append] using tail
    | switchable i =>
      have positive := ih (front ++ [⟨i,.positive⟩]) (by
        intro w member
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          constant (⟨i,.positive⟩ :: w) (signed_cons_mem i .positive member))
      have negative := ih (front ++ [⟨i,.negative⟩]) (by
        intro w member
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          constant (⟨i,.negative⟩ :: w) (signed_cons_mem i .negative member))
      simp only [List.append_assoc, List.cons_append, List.nil_append] at positive negative
      exact (positive_iff_smooth front (smoothAll rest) i _ negative).mp positive

/-- If the Jones polynomial is known at every corner except one, a
single full smoothing tests whether that corner shares the polynomial. -/
theorem corner_eq_iff_smoothed (front : BraidWord n) (pattern : Pattern n) (f : Int → Int)
    {target : BraidWord n} (member : target ∈ signings pattern)
    (other : ∀ w ∈ signings pattern, w ≠ target → jonesCoefficient ⟨n,front ++ w⟩ = f) :
    jonesCoefficient ⟨n,front ++ target⟩ = f ↔
      jonesCoefficient ⟨n,front ++ smoothAll pattern⟩ = multiplyLoopPower (variableCount pattern) f := by
  induction pattern generalizing front target with
  | nil =>
    have empty : target = [] := List.mem_singleton.mp member
    subst target
    rfl
  | cons entry rest ih =>
    cases entry with
    | fixed c =>
      obtain ⟨tail,tailMem,rfl⟩ := List.mem_map.mp member
      have step := ih (front ++ [c]) tailMem (by
        intro w wMem different
        have lifted : c :: w ≠ c :: tail := fun same => different (List.cons.inj same).2
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          other (c :: w) (List.mem_map_of_mem wMem) lifted)
      simpa only [smoothAll, variableCount, List.append_assoc, List.cons_append, List.nil_append] using step
    | switchable i =>
      obtain ⟨s,tail,tailMem,rfl⟩ := exists_signed_cons_of_mem member
      have sibling := smoothAll_eq_of_constant (front ++ [⟨i,s.flip⟩]) rest f (by
        intro w wMem
        have different : (⟨i,s.flip⟩ : Crossing n) :: w ≠ ⟨i,s⟩ :: tail := by
          intro same
          have signs : s.flip = s := congrArg Crossing.sign (List.cons.inj same).1
          cases s <;> cases signs
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          other (⟨i,s.flip⟩ :: w) (signed_cons_mem i s.flip wMem) different)
      have step := ih (front ++ [⟨i,s⟩]) tailMem (by
        intro w wMem different
        have lifted : (⟨i,s⟩ : Crossing n) :: w ≠ ⟨i,s⟩ :: tail :=
          fun same => different (List.cons.inj same).2
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          other (⟨i,s⟩ :: w) (signed_cons_mem i s wMem) lifted)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at step sibling
      exact step.trans (sign_iff_smooth front (smoothAll rest) i s _ sibling)

/-- If all other corners have unit Jones, compare the fully smoothed
closure with the unlink of `variableCount pattern + 1` components. -/
theorem corner_unit_iff_smoothed (pattern : Pattern n) {target : BraidWord n} (member : target ∈ signings pattern)
    (other : ∀ w ∈ signings pattern, w ≠ target → jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    jonesCoefficient ⟨n,target⟩ = oneCoefficient ↔
      jonesCoefficient ⟨n,smoothAll pattern⟩ = loopPowerCoefficient (variableCount pattern) := by
  have compare := corner_eq_iff_smoothed [] pattern oneCoefficient member
    (fun w h different => other w h different)
  simpa only [List.nil_append, multiplyLoopPower_one] using compare

theorem corner_unit_iff_smoothed_of_other_unknots (pattern : Pattern n) {target : BraidWord n}
    (member : target ∈ signings pattern) (other : ∀ w ∈ signings pattern, w ≠ target → IsUnknot ⟨n,w⟩) :
    jonesCoefficient ⟨n,target⟩ = oneCoefficient ↔
      jonesCoefficient ⟨n,smoothAll pattern⟩ = loopPowerCoefficient (variableCount pattern) :=
  corner_unit_iff_smoothed pattern member (fun w h different => jonesCoefficient_eq_one_of_isUnknot (other w h different))

/-- The Jones polynomial of an unlink fixes the component count of any
braid with that polynomial. -/
theorem closureCount_of_loopPolynomial (b : Braid) (k : Nat) (known : jonesCoefficient b = loopPowerCoefficient k) :
    closureCount (b.word.map Crossing.index) = k+1 := by
  have coefficients : coefficient (referencePolynomial b) = coefficient (loopPolynomial k) := by
    funext e
    rw [referencePolynomial_correct, known, coefficient_loopPolynomial]
  have value : jonesAtOne b = (-2 : Int)^k :=
    (weightedSum_congr coefficients (fun _ => 1)).trans (valueAtOne_loopPolynomial k)
  rw [jonesAtOne_eq_components] at value
  have abs := congrArg Int.natAbs value
  simp only [Int.natAbs_pow, show (-2 : Int).natAbs = 2 from rfl] at abs
  have count := (Nat.pow_right_inj (by decide : 1 < 2)).mp abs
  have positive := closureCount_positive (b.word.map Crossing.index)
  omega

theorem smoothAll_components_of_unit (pattern : Pattern n)
    (unit : ∀ w ∈ signings pattern, jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    closureCount ((smoothAll pattern).map Crossing.index) = variableCount pattern + 1 := by
  have smoothed := smoothAll_eq_of_constant [] pattern oneCoefficient (fun w h => unit w h)
  simp only [List.nil_append, multiplyLoopPower_one] at smoothed
  exact closureCount_of_loopPolynomial _ _ smoothed

/-- The component count of the fully smoothed braid can rule out unit
Jones at the last corner when the other corners have unit Jones. -/
theorem corner_nonunit_of_component_count (pattern : Pattern n) {target : BraidWord n}
    (member : target ∈ signings pattern)
    (other : ∀ w ∈ signings pattern, w ≠ target → jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (count : closureCount ((smoothAll pattern).map Crossing.index) ≠ variableCount pattern + 1) :
    jonesCoefficient ⟨n,target⟩ ≠ oneCoefficient := by
  intro unit
  exact count (closureCount_of_loopPolynomial _ _ ((corner_unit_iff_smoothed pattern member other).mp unit))

end Jones.CrossingCube
