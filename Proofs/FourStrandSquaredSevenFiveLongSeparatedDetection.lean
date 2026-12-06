import Proofs.FourStrandSquaredSevenFiveLongEndPrefixDetection
import Proofs.FourStrandSquaredSevenFiveLongSeparatedProfiles
import Proofs.FourStrandSquaredSevenFiveLongSeparatedResidues

/-! Jones exclusion for single squares in the first and third positions. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

private def normalizeDifference (s z : Int) : Int := if s = 1 then z else 1-z

private theorem normalized_data (a b c d e f g z : Int) (short : a = 1 ∨ a = -1)
    (same : c = a) (difference : z = 0 ∨ z = 1)
    (area : a*b+(a+c)*d+(a+c+e)*f = 0)
    (balance : a+c+e+g-(b+d+f) = z)
    (core : forwardSevenSecondCore id a b c d (a+c+e) f z = 0) :
    let E := a*e
    let F := a*f
    let D := a*d
    let Z := normalizeDifference a z
    (Z = 0 ∨ Z = 1) ∧
      fiveLongSeparatedSlope id E F Z*D*(D+(E+2)*F-1)+fiveLongSeparatedConstant id E F Z = 0 ∧
      List.ofFn (fiveLongSeparatedExponents a E F Z D) = [a,b,c,d,e,f,g] := by
  subst c
  let B := a*b
  let D := a*d
  let E := a*e
  let F := a*f
  let Z := normalizeDifference a z
  have square : a*a = 1 := by rcases short with rfl | rfl <;> decide
  have scale (n : Int) : a*(a*n) = n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have scalePair (p q : Int) : (a*p)*(a*q) = p*q := by
    calc
      _ = (a*a)*(p*q) := by ac_rfl
      _ = p*q := by rw [square,Int.one_mul]
  have xEq : E+2 = a*(a+a+e) := by
    dsimp only [E]
    rw [Int.mul_add,Int.mul_add,square]
    omega
  have areaEq : B+2*D+(E+2)*F = 0 := by
    have equality : B+2*D+(E+2)*F = a*b+(a+a)*d+(a+a+e)*f := by
      rw [xEq]
      simp only [B,D,F,scalePair]
      grind only
    exact equality.trans area
  have normCore : forwardSevenSecondCore id 1 B 1 D (E+2) F Z = 0 := by
    rw [xEq]
    rcases short with rfl | rfl
    · simpa [B,D,F,Z,normalizeDifference] using core
    · have flipped := (forwardSevenSecondCore_negate (-1) b (-1) d (-1+(-1)+e) f z).trans core
      simpa [B,D,F,Z,normalizeDifference] using flipped
  have bValue : B = -(2*D+(E+2)*F) := by omega
  have quadratic := fiveLongSeparated_quadratic E D F Z
  change forwardSevenSecondCore id 1 (-(2*D+(E+2)*F)) 1 D (E+2) F Z =
    fiveLongSeparatedSlope id E F Z*D*(D+(E+2)*F-1)+fiveLongSeparatedConstant id E F Z at quadratic
  rw [← bValue,normCore] at quadratic
  have zCases : Z = 0 ∨ Z = 1 := by
    rcases short with rfl | rfl <;> simp [Z,normalizeDifference] <;> omega
  have zRecover : (if a = 1 then Z else 1-Z) = z := by
    rcases short with rfl | rfl <;> simp [Z,normalizeDifference] <;> omega
  have terminal : (if a = 1 then Z else 1-Z)+a*(B+D+F-(E+2)) = g := by
    have rescale : a*(B+D+F-(E+2)) = (b+d+f)-(a+a+e) := by
      calc
        _ = (a*B+a*D+a*F)-a*(E+2) := by simp only [Int.mul_sub,Int.mul_add]
        _ = (b+d+f)-(a+a+e) := by rw [xEq]; simp only [B,D,F,scale]
    rw [zRecover,rescale]
    omega
  refine ⟨zCases,quadratic.symm,?_⟩
  change [a,a*(-(2*D+(E+2)*F)),a,a*D,a*E,a*F,
    (if a=1 then Z else 1-Z)+a*(-(2*D+(E+2)*F)+D+F-(E+2))] = [a,b,a,d,e,f,g]
  rw [← bValue,terminal]
  simp only [B,D,E,F,scale]

/-- Normalizing the overall sign preserves an exponent of magnitude at least three. -/
theorem KernelRun.scaled_signedCopies_long (r : KernelRun) (s : Int) (sign : s = 1 ∨ s = -1)
    (long : 3 ≤ r.copies) :
    s*r.signedCopies ≤ -3 ∨ 3 ≤ s*r.signedCopies := by
  obtain ⟨side,sg,n⟩ := r
  change 3 ≤ n at long
  rcases sign with rfl | rfl <;> cases sg <;>
    simp [KernelRun.signedCopies,Sign.exponent] <;> omega

private theorem unit_cap (n : Int) (short : n = 1 ∨ n = -1) :
    capSquaredExponent 3 n = n := by
  rcases short with rfl | rfl <;> decide

/-- A seven-run seed with five longer runs cannot have unit Jones
if the two single squares occupy the first and third positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_third
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 2 then r.copies = 1 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := a.signedCopies
  let x := s+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let E := s*e.signedCopies
  let F := s*f.signedCopies
  let D := s*d.signedCopies
  let Z := normalizeDifference s z
  let w := fiveLongSeparatedExponents s E F Z D
  have shortA : s = 1 ∨ s = -1 := a.signedCopies_of_single_square (bounds 0)
  have shortC : c.signedCopies = 1 ∨ c.signedCopies = -1 := c.signedCopies_of_single_square (bounds 2)
  have survived := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor 0 2 bounds unit
  have capSame := List.all_eq_true.mp sevenFiveLongPairSurvivors_zero_two_sameSign _ survived
  change (capSquaredExponent 3 s == capSquaredExponent 3 c.signedCopies) = true at capSame
  rw [unit_cap _ shortA,unit_cap _ shortC] at capSame
  have same : c.signedCopies = s := (beq_iff_eq.mp capSame).symm
  have ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨normDiff,root,exponents⟩ := normalized_data s b.signedCopies c.signedCopies d.signedCopies
    e.signedCopies f.signedCopies g.signedCopies z shortA same difference area rfl core
  have eLong := e.scaled_signedCopies_long s shortA (bounds 4)
  have fLong := f.scaled_signedCopies_long s shortA (bounds 5)
  have rectangle := fiveLongSeparated_root_bounded E D F Z eLong fLong normDiff root
  have rejected := fiveLongSeparated_trace_rejects_root s E F Z D shortA normDiff rectangle root
  have required := sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w exponents
    ha hb hc hd he hf hg positive factor unit
  have bothTraces := sevenSquaredTraceTests_of_necessary required
  have trace := (Bool.and_eq_true_iff.mp bothTraces).2
  change sevenSquaredTraceTest65537 w = true at trace
  rw [sevenSquaredTraceTest65537Table_eq] at rejected
  exact Bool.noConfusion (trace.symm.trans rejected)

private theorem reflected_first_third_excluded
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 3 ∨ k = 5 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    False := by
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  have boundsSwapped (k : Fin 7) : let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 5 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies := by
    simpa only [or_comm] using bounds k
  exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_third
    seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
    (sevenSquaredPrefixReflection_fiveLong_bounds a b c d e f g 5 3 boundsSwapped) reflectedUnit

/-- Representatives after the endpoint and first-third exclusions. -/
def sevenFiveLongRemainingAfterSeparated : List (Fin 7 × Fin 7) :=
  sevenFiveLongRemainingUnitPositionRepresentatives.erase (0,2)

/-- Four position representatives remain with five longer runs. -/
theorem squared_first_seven_unitJones_fiveLong_remaining_after_first_third
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ i j : Fin 7,
      (∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
        if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies) ∧
      ((i,j) ∈ sevenFiveLongRemainingAfterSeparated ∨
        (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ∈ sevenFiveLongRemainingAfterSeparated) := by
  obtain ⟨i,j,bounds,representative⟩ := squared_first_seven_unitJones_fiveLong_remaining_positions
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  have originalDistinct : (i,j) ≠ ((0,2) : Fin 7 × Fin 7) := by
    intro same
    have first : i = 0 := congrArg Prod.fst same
    have third : j = 2 := congrArg Prod.snd same
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_third
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have reflectedDistinct :
      (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ≠ ((0,2) : Fin 7 × Fin 7) := by
    intro same
    have jEq : sevenSquaredPrefixReflection j = 0 := congrArg Prod.fst same
    have iEq : sevenSquaredPrefixReflection i = 2 := congrArg Prod.snd same
    have fifth : j = sevenSquaredPrefixReflection 0 := by
      simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection jEq
    have third : i = sevenSquaredPrefixReflection 2 := by
      simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection iEq
    change j = 5 at fifth
    change i = 3 at third
    subst i
    subst j
    exact reflected_first_third_excluded v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  refine ⟨i,j,bounds,?_⟩
  rcases representative with original | reflected
  · exact Or.inl ((List.mem_erase_of_ne originalDistinct).mpr original)
  · exact Or.inr ((List.mem_erase_of_ne reflectedDistinct).mpr reflected)

end Jones.TL₄.FoldKernelTransfer
