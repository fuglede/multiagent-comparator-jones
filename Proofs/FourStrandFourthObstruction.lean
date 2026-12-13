import Proofs.FourStrandFourthNorm

/-!
For a knot with unit Jones polynomial and absolute writhe five,
the four-strand coloring action at the fourth root cannot agree with
that of a single end run between arbitrary three-braid pieces.
-/

namespace Jones.TL₄.FourthRoot

open Lean.Grind Exchange ColorSpecialization
local notation "expRun" => MiddlePowers.exponent

private theorem fixed_five (v : BraidWord 3) (knot : IsKnot ⟨3,v⟩)
    (unit : jonesCoefficient ⟨3,v⟩ = oneCoefficient)
    (w : writhe v = 5 ∨ writhe v = -5) :
    (1+t+t*t)*linearColorFixedDeterminant t ti v = (⟨7,0⟩ : E) ∨
    (1+t+t*t)*linearColorFixedDeterminant t ti v = (⟨0,7⟩ : E) := by
  have eq := unitJones_fixed power (by decide +kernel) power_add v knot unit
  rw [show power 1 = t by decide +kernel, show power (-1) = ti by decide +kernel] at eq
  have n : (writhe v).natAbs/2 = 2 := by omega
  rw [eq,n,normalizedBurauLaurent_writhe_five]
  rcases w with h|h <;> rw [h] <;> decide +kernel

private theorem sum_cases (n : Int) :
    sum n = ⟨0,0⟩ ∨ sum n = ⟨1,0⟩ ∨ sum n = ⟨1,1⟩ ∨ sum n = ⟨0,1⟩ := by
  unfold sum
  split <;> repeat' first | split | decide +kernel

private theorem phase_bound (n : Int) :
    (-1) ≤ (phase n).real ∧ (phase n).real ≤ 1 ∧ -1 ≤ (phase n).imag ∧ (phase n).imag ≤ 1 := by
  unfold phase
  split <;> repeat' first | split | decide +kernel

private theorem impossible (x : E) (h : -2 ≤ x.real ∧ x.real ≤ 2 ∧ -2 ≤ x.imag ∧ x.imag ≤ 2)
    (n e : Int)
    (eq : sum n * (1-x+phase e) = (⟨7,0⟩ : E) ∨ sum n * (1-x+phase e) = (⟨0,7⟩ : E)) :
    False := by
  have b := phase_bound e
  rcases eq with eq|eq <;> have r := congrArg Quadratic.real eq <;> have i := congrArg Quadratic.imag eq
  all_goals
    simp only [real_add, real_sub, real_mul, imag_add, imag_sub, imag_mul,
      show (1:E) = ⟨1,0⟩ from rfl] at r i
    rcases sum_cases n with s|s|s|s <;> rw [s] at r i <;> dsimp only at r i <;> omega

/-- This hypothesis on the action allows any number of extra fourth powers. -/
theorem unitJones_no_single (v : BraidWord 3) (knot : IsKnot ⟨3,v⟩)
    (unit : jonesCoefficient ⟨3,v⟩ = oneCoefficient) (w : writhe v = 5 ∨ writhe v = -5)
    (g h : BraidWord 2) (n : List Sign)
    (eq : ∀ u, linearColorWord t ti v u = linearColorWord t ti (single g h n) u) : False := by
  have d := fixed_five v knot unit w
  have a := single_det t ti inv g h n
  dsimp only at a
  have b := determinant (g ++ h)
  dsimp only at b
  rw [same_action t ti _ _ eq, a, b, run_sum] at d
  exact impossible _ (trace_bound (g ++ h)) _ _ d

private theorem residue_three (n e : Int) (x : E) (bound : x.real ≤ 2)
    (w : Int) (abs : w = 3 ∨ w = -3) (wr : (e+n)%4 = w%4)
    (eq : (1+t+t*t)*(power ((w-3)/2)*SparseLaurent.weightedEval power [(0,1)]) =
      sum n*(1-x+phase e)) : n%4 = (-w)%4 := by
  have pos : (1+t+t*t)*(power ((3-3)/2)*SparseLaurent.weightedEval power [(0,1)]) =
      (⟨0,-1⟩ : E) := by decide +kernel
  have neg : (1+t+t*t)*(power ((-3-3)/2)*SparseLaurent.weightedEval power [(0,1)]) =
      (⟨-1,0⟩ : E) := by decide +kernel
  apply Classical.byContradiction
  intro fail
  have cases : n%4 = 0 ∨ n%4 = 2 ∨ n%4 = w%4 := by omega
  have ev (s : sum n = ⟨0,0⟩ ∨ sum n = ⟨1,1⟩) (v : E)
      (z : sum n*v = (⟨0,-1⟩ : E) ∨ sum n*v = (⟨-1,0⟩ : E)) : False := by
    rcases z with z|z <;> have r := congrArg Quadratic.real z <;> have i := congrArg Quadratic.imag z
    all_goals
      rcases s with s|s <;> simp only [s,real_mul,imag_mul] at r i <;> omega
  have c : n%4 = w%4 := by
    apply Classical.byContradiction
    intro ne
    have s : sum n = ⟨0,0⟩ ∨ sum n = ⟨1,1⟩ := by
      rcases cases with c|c|c
      · left; unfold sum; rw [ite_eq_left c]; rfl
      · right; simp [sum,c]
      · exact False.elim (ne c)
    apply ev s (1-x+phase e)
    rw [← eq]
    rcases abs with rfl|rfl
    · exact .inl pos
    · exact .inr neg
  have p : phase e = ⟨1,0⟩ := by
    have h : e%4 = 0 := by omega
    unfold phase
    rw [ite_eq_left h]
    rfl
  rw [p] at eq
  rcases abs with rfl|rfl
  · have s : sum n = ⟨0,1⟩ := by simp [sum,c]
    rw [pos,s] at eq
    have i := congrArg Quadratic.imag eq
    simp only [imag_mul, real_add, imag_add, real_sub, imag_sub, show (1:E) = ⟨1,0⟩ from rfl] at i
    omega
  · have s : sum n = ⟨1,0⟩ := by simp [sum,c]; rfl
    rw [neg,s] at eq
    have r := congrArg Quadratic.real eq
    simp only [real_mul, real_add, imag_add, real_sub, imag_sub, show (1:E) = ⟨1,0⟩ from rfl] at r
    omega

/-- At absolute writhe three the surviving run has the residue of the writhe's sign. -/
theorem unitJones_single_three (v : BraidWord 3) (knot : IsKnot ⟨3,v⟩)
    (unit : jonesCoefficient ⟨3,v⟩ = oneCoefficient) (w : writhe v = 3 ∨ writhe v = -3)
    (g h : BraidWord 2) (n : List Sign)
    (eq : ∀ u, linearColorWord t ti v u = linearColorWord t ti (single g h n) u)
    (wr : (exponent (g ++ h)+expRun n)%4 = writhe v%4) :
    expRun n % 4 = (-writhe v)%4 := by
  have d := unitJones_fixed power (by decide +kernel) power_add v knot unit
  have n3 : (writhe v).natAbs/2 = 1 := by omega
  rw [show power 1 = t by decide +kernel, show power (-1) = ti by decide +kernel,
    n3, normalizedBurauLaurent_small.2, same_action t ti _ _ eq] at d
  have a := single_det t ti inv g h n
  dsimp only at a
  have b := determinant (g ++ h)
  dsimp only at b
  rw [d, b, run_sum] at a
  exact residue_three _ _ _ (trace_bound _).2.1 _ w wr a

private theorem silent (l : List Sign) (z : expRun l % 4 = 0) (u : Fin 4 → E) :
    linearColorWord t ti (MiddlePowers.run 2 l) u = u :=
  silent_run t ti inv l (by rw [run_sum]; simp [sum,z]) u

private theorem erase_first (g h : BraidWord 2) (m n : List Sign) (hm : expRun m % 4 = 0)
    (u : Fin 4 → E) : linearColorWord t ti (EndPowers.word g h m n) u =
      linearColorWord t ti (single (g ++ h) [] n) u := by
  rw [EndPowers.word, single, List.map_append, List.map_nil,
    ColorSpecialization.append, ColorSpecialization.append, silent m hm]
  repeat' rw [ColorSpecialization.append]

private theorem erase_last (g h : BraidWord 2) (m n : List Sign) (hn : expRun n % 4 = 0)
    (u : Fin 4 → E) : linearColorWord t ti (EndPowers.word g h m n) u =
      linearColorWord t ti (single g h m) u := by
  rw [EndPowers.word, single]
  repeat' rw [ColorSpecialization.append]
  rw [silent n hn, linearColorWord]

/-- At absolute writhe five neither of two end runs is divisible by four. -/
theorem unitJones_no_fourths (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,EndPowers.word g h m n⟩)
    (unit : jonesCoefficient ⟨3,EndPowers.word g h m n⟩ = oneCoefficient)
    (w : writhe (EndPowers.word g h m n) = 5 ∨ writhe (EndPowers.word g h m n) = -5) :
    expRun m % 4 ≠ 0 ∧ expRun n % 4 ≠ 0 := by
  exact ⟨fun hm => unitJones_no_single _ knot unit w (g ++ h) [] n (erase_first g h m n hm),
         fun hn => unitJones_no_single _ knot unit w g h m (erase_last g h m n hn)⟩

/-- At absolute writhe three deleting either fourth-power run fixes the other residue. -/
theorem unitJones_fourths_three (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,EndPowers.word g h m n⟩)
    (unit : jonesCoefficient ⟨3,EndPowers.word g h m n⟩ = oneCoefficient)
    (w : writhe (EndPowers.word g h m n) = 3 ∨ writhe (EndPowers.word g h m n) = -3) :
    let r := (-writhe (EndPowers.word g h m n))%4
    (expRun m % 4 = 0 → expRun n % 4 = r) ∧ (expRun n % 4 = 0 → expRun m % 4 = r) := by
  have e : exponent (g ++ h) = exponent g + exponent h := by simp [exponent]
  constructor
  · intro hm
    apply unitJones_single_three _ knot unit w (g ++ h) [] n (erase_first g h m n hm)
    rw [List.append_nil, e, EndPowers.writhe_word]
    omega
  · intro hn
    apply unitJones_single_three _ knot unit w g h m (erase_last g h m n hn)
    rw [e, EndPowers.writhe_word]
    omega

end Jones.TL₄.FourthRoot
