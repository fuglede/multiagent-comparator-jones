import Proofs.KhovanovRationalBarNatanTruncation

/-! Lift the square-zero relation of the first Bar–Natan correction
from the binary cube to the signed integral cube. -/

namespace Jones.Khovanov.UnreducedCube

open BarNatanConcreteSaddles (edgeCoefficient correctionRule localCoefficient splitAt)
open BraidCubeDifferential (leftSource)
open CubeSigns (edgeSign raise square_sign)
open BasepointSaddle (mul_sum_map sum_map_mul sum_swap)
open IntegralRank (sum_intCast clear_denominators)
open RationalFiltration (Linear Cochain add scale zero)

variable {n : Nat} {word : BraidWord n}

private abbrev ReducedState (word : BraidWord n) := ConcreteCube.State word

private theorem correction_step {i : Fin word.length} {s t : ReducedState word}
    (h : edgeCoefficient correctionRule i s t = true) :
    s.bits i = false ∧ t.bits = raise s.bits i ∧ s.color = t.color ∧ s.color (leftSource word i) = !splitAt i s := by
  have edge : correctionCoefficient i (s, true) (t, true) = true := by
    simpa only [marked_correctionCoefficient, Bool.true_and] using h
  obtain ⟨enabled, bits, localRule⟩ := (correctionCoefficient_iff i (s, true) (t, true)).mp edge
  have local' : localCoefficient correctionRule i s t = true := by simpa only [localCoefficient, color_marked] using localRule
  have term := (BarNatanConcreteSaddles.correction_iff i s t enabled bits).mp local'
  exact ⟨enabled, bits, term⟩

private theorem same_raise_index {bits : Fin n → Bool} {i j : Fin n} (hi : bits i = false)
    (eq : raise bits i = raise bits j) : i = j := by
  apply Classical.byContradiction
  intro different
  have atI := congrFun eq i
  simp [raise, different, hi] at atI

private theorem correction_entry_of_edge {i : Fin word.length} {s t : ReducedState word}
    (edge : edgeCoefficient correctionRule i s t = true) :
    signedReducedCorrectionEntry s t = signedReducedCorrectionCoefficient i s t := by
  unfold signedReducedCorrectionEntry
  rw [← sum_delta_int (List.finRange word.length) (List.nodup_finRange _) i (List.mem_finRange i)
    (fun j => signedReducedCorrectionCoefficient j s t)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases same : j = i
  · simp [same]
  · have off : edgeCoefficient correctionRule j s t = false := by
      apply Bool.eq_false_iff.mpr
      intro another
      have bits := (correction_step another).2.1.symm.trans (correction_step edge).2.1
      exact same (same_raise_index (correction_step another).1 bits)
    simp [same, signedReducedCorrectionCoefficient, off]

private theorem correction_edge_of_entry {s t : ReducedState word} (nonzero : signedReducedCorrectionEntry s t ≠ 0) :
    ∃ i, edgeCoefficient correctionRule i s t = true := by
  apply Classical.byContradiction
  intro absent
  have off (i : Fin word.length) : edgeCoefficient correctionRule i s t = false :=
    Bool.eq_false_iff.mpr (fun h => absent ⟨i,h⟩)
  exact nonzero (by simp [signedReducedCorrectionEntry, signedReducedCorrectionCoefficient, off, sum_const_zero])

private def colorSign (x : Bool) : Int := if x then 1 else -1

private theorem correction_entry_sign {i : Fin word.length} {s t : ReducedState word}
    (edge : edgeCoefficient correctionRule i s t = true) :
    signedReducedCorrectionEntry s t = edgeSign s.bits i * colorSign (s.color (leftSource word i)) := by
  rw [correction_entry_of_edge edge]
  have localSign := (correction_step edge).2.2.2
  simp only [signedReducedCorrectionCoefficient, edge, ↓reduceIte, Int.mul_one]
  change edgeSign s.bits i * (if splitAt i s then -1 else 1) = _
  rw [localSign]
  cases splitAt i s <;> rfl

private theorem correction_entry_unit_or_zero (s t : ReducedState word) :
    signedReducedCorrectionEntry s t = 0 ∨ signedReducedCorrectionEntry s t = 1 ∨ signedReducedCorrectionEntry s t = -1 := by
  by_cases zero : signedReducedCorrectionEntry s t = 0
  · exact Or.inl zero
  · obtain ⟨i, edge⟩ := correction_edge_of_entry zero
    right
    rw [correction_entry_sign edge]
    unfold edgeSign colorSign
    split <;> split <;> decide

private theorem next_index {bits : Fin n → Bool} {i j : Fin n} (enabled : raise bits i j = false) :
    i ≠ j ∧ bits j = false := by
  have different : i ≠ j := by
    rintro rfl
    simp [raise] at enabled
  exact ⟨different, by simpa [raise, Ne.symm different] using enabled⟩

private theorem turned_on {bits : Fin n → Bool} {i j k : Fin n} (off : bits k = false) :
    raise (raise bits i) j k = true ↔ k = i ∨ k = j := by
  by_cases first : k = i <;> by_cases second : k = j <;> simp [raise, off, first, second]

private theorem second_paths_swap {bits : Fin n → Bool} {i j k l : Fin n}
    (hi : bits i = false) (hj : bits j = false) (ij : i ≠ j) (ik : i ≠ k)
    (finish : raise (raise bits i) j = raise (raise bits k) l) : k = j ∧ l = i := by
  have iFin : raise (raise bits i) j i = true := (turned_on hi).mpr (Or.inl rfl)
  have iOther := (turned_on hi).mp ((congrFun finish i).symm.trans iFin)
  have jFin : raise (raise bits i) j j = true := (turned_on hj).mpr (Or.inr rfl)
  have jOther := (turned_on hj).mp ((congrFun finish j).symm.trans jFin)
  have li := (iOther.resolve_left ik).symm
  exact ⟨(jOther.resolve_right (fun eq => ij (li.symm.trans eq.symm))).symm, li⟩

private theorem correction_products_opposite {s t u v : ReducedState word} (distinct : u ≠ v)
    (first : signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t ≠ 0)
    (second : signedReducedCorrectionEntry s v * signedReducedCorrectionEntry v t ≠ 0) :
    signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t =
      -(signedReducedCorrectionEntry s v * signedReducedCorrectionEntry v t) := by
  obtain ⟨i, si⟩ := correction_edge_of_entry (s := s) (t := u) (fun eq => first (by rw [eq, Int.zero_mul]))
  obtain ⟨j, uj⟩ := correction_edge_of_entry (s := u) (t := t) (fun eq => first (by rw [eq, Int.mul_zero]))
  obtain ⟨k, sk⟩ := correction_edge_of_entry (s := s) (t := v) (fun eq => second (by rw [eq, Int.zero_mul]))
  obtain ⟨l, vl⟩ := correction_edge_of_entry (s := v) (t := t) (fun eq => second (by rw [eq, Int.mul_zero]))
  obtain ⟨siOff, uBits, uColor, _⟩ := correction_step si
  obtain ⟨ujOff, tBitsU, _, _⟩ := correction_step uj
  obtain ⟨_, vBits, vColor, _⟩ := correction_step sk
  obtain ⟨_, tBitsV, _, _⟩ := correction_step vl
  have different : i ≠ k := by
    rintro rfl
    exact distinct (ConcreteCube.State.ext_by_bits_color (uBits.trans vBits.symm) (uColor.symm.trans vColor))
  rw [uBits] at ujOff tBitsU
  rw [vBits] at tBitsV
  obtain ⟨ij, sjOff⟩ := next_index ujOff
  obtain ⟨kEq, lEq⟩ := second_paths_swap siOff sjOff ij different (tBitsU.symm.trans tBitsV)
  subst k
  subst l
  rw [correction_entry_sign si, correction_entry_sign uj, correction_entry_sign sk, correction_entry_sign vl,
    uBits, vBits, ← uColor, ← vColor]
  let a := colorSign (s.color (leftSource word i))
  let b := colorSign (s.color (leftSource word j))
  change (edgeSign s.bits i * a) * (edgeSign (raise s.bits i) j * b) =
    -((edgeSign s.bits j * b) * (edgeSign (raise s.bits j) i * a))
  calc
    _ = (edgeSign s.bits i * edgeSign (raise s.bits i) j) * (a * b) := by ac_rfl
    _ = -((edgeSign s.bits j * edgeSign (raise s.bits j) i) * (a * b)) := by
      rw [square_sign s.bits ij siOff sjOff, Int.neg_mul]
    _ = _ := by congr 1; ac_rfl

private theorem parity_correction_coefficient (i : Fin word.length) (s t : ReducedState word) :
    parity (signedReducedCorrectionCoefficient i s t) = edgeCoefficient correctionRule i s t := by
  have cube : parity (edgeSign s.bits i) = true := by unfold edgeSign; split <;> decide
  unfold signedReducedCorrectionCoefficient
  rw [parity_mul, parity_mul, cube, Bool.true_and]
  cases SaddleEnumeration.sameCircle (ConcreteCube.rows word s.bits)
    (BraidCubeDifferential.leftSource word i) (BraidCubeDifferential.rightSource word i) <;>
    cases edgeCoefficient correctionRule i s t <;> decide

/-- The integral signed coefficient of H on reduced rationalizable
cochains. -/
def signedReducedCorrection (v : ReducedState word → Int) : ReducedState word → Int :=
  fun t => ((ConcreteCube.states word).map (fun s => v s * signedReducedCorrectionEntry s t)).sum

private theorem parity_correction_entry (s t : ReducedState word) :
    parity (signedReducedCorrectionEntry s t) = Linearization.sum (List.finRange word.length)
      (fun i => edgeCoefficient correctionRule i s t) := by
  simp only [signedReducedCorrectionEntry, parity_sum, parity_correction_coefficient]

theorem modTwo_signedReducedCorrection (v : ReducedState word → Int) :
    ReducedScalars.modTwo (signedReducedCorrection v) = BarNatanConjugation.correction (ReducedScalars.modTwo v) := by
  funext t
  change parity (((ConcreteCube.states word).map (fun s => v s * signedReducedCorrectionEntry s t)).sum) = _
  simp only [parity_sum, parity_mul, parity_correction_entry, BarNatanConjugation.correction,
    BarNatanConcreteSaddles.extendWith, ReducedScalars.modTwo, Linearization.sum_and_left]

private theorem parity_contracted_square (s t : ReducedState word) :
    parity (((ConcreteCube.states word).map
      (fun u => signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t)).sum) = false := by
  let e (u : ReducedState word) : Int := if u == s then 1 else 0
  have column : signedReducedCorrection e = signedReducedCorrectionEntry s := by
    funext t
    unfold signedReducedCorrection
    rw [← sum_delta_int (ConcreteCube.states word) (ConcreteCube.states_nodup word) s (ConcreteCube.mem_states s)
      (fun u => signedReducedCorrectionEntry u t)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases same : u = s <;> simp [e, same]
  have square := BarNatanConjugation.correction_square (ReducedScalars.modTwo e)
  rw [← modTwo_signedReducedCorrection, ← modTwo_signedReducedCorrection, column] at square
  exact congrFun square t

private theorem sum_nonpositive (ls : List α) (f : α → Int) (nonpos : ∀ a ∈ ls, f a ≤ 0) :
    (ls.map f).sum ≤ 0 := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    have first := nonpos a List.mem_cons_self
    have tail := ih (fun b hb => nonpos b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_le_one (ls : List α) (nd : ls.Nodup) (f : α → Int)
    (bound : ∀ a ∈ ls, f a ≤ 1) (separate : ∀ a ∈ ls, ∀ b ∈ ls, a ≠ b → 0 < f a → f b ≤ 0) :
    (ls.map f).sum ≤ 1 := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨outside, noDupRest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases first : 0 < f a
    · have aBound := bound a List.mem_cons_self
      have tail := sum_nonpositive rest f (fun b hb => separate a List.mem_cons_self b
        (List.mem_cons_of_mem _ hb) (fun eq => outside (eq.symm ▸ hb)) first)
      omega
    · have tail := ih noDupRest (fun b hb => bound b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc => separate b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
      omega

private theorem sum_neg (ls : List α) (f : α → Int) : (ls.map (fun a => -f a)).sum = -(ls.map f).sum := by
  induction ls with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, Int.neg_add]

private theorem product_unit_or_zero {s t u : ReducedState word} :
    let value := signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t
    value = 0 ∨ value = 1 ∨ value = -1 := by
  dsimp only
  rcases correction_entry_unit_or_zero s u with left | left | left <;>
    rcases correction_entry_unit_or_zero u t with right | right | right <;> simp [left, right]

private theorem contracted_square (s t : ReducedState word) :
    ((ConcreteCube.states word).map (fun u => signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t)).sum = 0 := by
  let ls := ConcreteCube.states word
  let f (u : ReducedState word) := signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t
  have range (u : ReducedState word) : -1 ≤ f u ∧ f u ≤ 1 := by
    change -1 ≤ f u ∧ f u ≤ 1
    have cases := product_unit_or_zero (s := s) (t := t) (u := u)
    change f u = 0 ∨ f u = 1 ∨ f u = -1 at cases
    omega
  have opposite {u v : ReducedState word} (distinct : u ≠ v) (hu : f u ≠ 0) (hv : f v ≠ 0) : f u = -f v :=
    correction_products_opposite distinct hu hv
  have upper := sum_le_one ls (ConcreteCube.states_nodup _) f (fun u _ => (range u).2) (by
    intro u _ v _ different one
    by_cases hv : f v = 0
    · omega
    · have equal := opposite different (by omega) hv
      omega)
  have lower := sum_le_one ls (ConcreteCube.states_nodup _) (fun u => -f u) (fun u _ => by have := (range u).1; omega) (by
    intro u _ v _ different one
    by_cases hv : f v = 0
    · omega
    · have equal := opposite different (by omega) hv
      omega)
  rw [sum_neg] at lower
  have even := eq_twice_of_parity_false (parity_contracted_square s t)
  change (ls.map f).sum = 2 * ((ls.map f).sum / 2) at even
  change (ls.map f).sum = 0
  omega

/-- The signed H correction itself squares to zero over the integers. -/
theorem signedReducedCorrection_square (v : ReducedState word → Int) :
    signedReducedCorrection (signedReducedCorrection v) = fun _ => 0 := by
  funext t
  unfold signedReducedCorrection
  simp only [sum_map_mul]
  rw [sum_swap (ConcreteCube.states word) (ConcreteCube.states word) (fun u s =>
    v s * signedReducedCorrectionEntry s u * signedReducedCorrectionEntry u t)]
  simp only [Int.mul_assoc, ← mul_sum_map, contracted_square, Int.mul_zero, sum_const_zero]

theorem rationalize_signedReducedCorrection (v : ReducedState word → Int) :
    (fun s => (signedReducedCorrection v s : Rat)) = rationalReducedCorrection word (fun s => (v s : Rat)) := by
  funext t
  simp only [signedReducedCorrection, rationalReducedCorrection_apply, sum_intCast, Rat.intCast_mul]

/-- The signed H correction squares to zero over the rationals. -/
theorem rationalReducedCorrection_square (v : ReducedCochain word) :
    rationalReducedCorrection word (rationalReducedCorrection word v) = zero := by
  let δ := rationalReducedCorrection word
  obtain ⟨a, nonzero, integral, lift⟩ := clear_denominators (ConcreteCube.states word) ConcreteCube.mem_states v
  have equivalent := congrArg (fun w => δ (δ w)) lift
  change δ (δ (fun s => (integral s : Rat))) = δ (δ (scale a v)) at equivalent
  dsimp only [δ] at equivalent
  rw [← rationalize_signedReducedCorrection, ← rationalize_signedReducedCorrection, signedReducedCorrection_square,
    (rationalReducedCorrection word).map_scale, (rationalReducedCorrection word).map_scale] at equivalent
  funext t
  have atT := congrFun equivalent t
  change 0 = a * δ (δ v) t at atT
  exact (Rat.mul_eq_zero.mp atT.symm).resolve_left nonzero

/-- The signed rational H correction has bidegree (1,2). -/
theorem rationalReducedCorrection_supported {degree : Int × Int} {v : ReducedCochain word}
    (support : ∀ s, s.bidegree ≠ degree → v s = 0)
    (t : ReducedState word) (away : t.bidegree ≠ (degree.1 + 1, degree.2 + 2)) :
    rationalReducedCorrection word v t = 0 := by
  rw [rationalReducedCorrection_apply]
  have vanish (s : ReducedState word) : v s * (signedReducedCorrectionEntry s t : Rat) = 0 := by
    by_cases same : s.bidegree = degree
    · have noEdge : signedReducedCorrectionEntry s t = 0 := by
        apply Classical.byContradiction
        intro nonzero
        obtain ⟨i, edge⟩ := correction_edge_of_entry nonzero
        obtain ⟨enabled,bits, _⟩ := correction_step edge
        have local' : localCoefficient correctionRule i s t = true := by
          simpa [BarNatanConcreteSaddles.edgeCoefficient, enabled, bits, raise, ConcreteCube.raise] using edge
        exact away (same ▸ BarNatanConcreteSaddles.correction_bidegree i s t enabled bits local')
      rw [noEdge, Rat.intCast_zero, Rat.mul_zero]
    · rw [support s same, Rat.zero_mul]
  simp only [vanish]
  generalize ConcreteCube.states word = basis
  induction basis <;> simp_all [Rat.zero_add]

end Jones.Khovanov.UnreducedCube
