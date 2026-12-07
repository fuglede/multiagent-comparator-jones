import Proofs.KhovanovUnreducedHomogeneous

/-! The rational marked-label decomposition and the signed commutator
identify the unreduced braid cube with the reduced Bar–Natan cube
modulo `H²`. -/

namespace Jones.Khovanov.UnreducedCube

open RationalFiltration (Linear Cochain add sub scale zero)
open IntegralRank (sum_intCast clear_denominators)

variable {n : Nat} {word : BraidWord n}

private theorem sum_add_rat (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => exact (Rat.zero_add 0).symm
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem sum_scale_rat (l : List α) (a : Rat) (f : α → Rat) :
    (l.map (fun x => a * f x)).sum = a * (l.map f).sum := by
  induction l with
  | nil => exact (Rat.mul_zero a).symm
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, Rat.mul_add, ih]

private theorem sum_zero_rat (l : List α) : (l.map (fun _ => (0 : Rat))).sum = 0 := by
  induction l <;> simp_all [Rat.zero_add]

private def matrix (basis : List α) (coeff : α → β → Int) : Linear α β where
  map v := fun t => (basis.map (fun s => v s * (coeff s t : Rat))).sum
  map_add u v := by
    funext t
    change (basis.map (fun s => (u s + v s) * (coeff s t : Rat))).sum = _
    simpa only [add, Rat.add_mul] using sum_add_rat basis (fun s => u s * (coeff s t : Rat))
      (fun s => v s * (coeff s t : Rat))
  map_scale a v := by
    funext t
    change (basis.map (fun s => (a * v s) * (coeff s t : Rat))).sum = _
    simpa only [scale, Rat.mul_assoc] using sum_scale_rat basis a (fun s => v s * (coeff s t : Rat))

private def raiseLinear (word : BraidWord n) : Linear (State word) :=
  matrix (states word) (fun s t => (raisingCircles s t).length)

private def correctionEntry (s t : State word) : Int :=
  ((List.finRange word.length).map (fun i => signedCorrectionCoefficient i s t)).sum

private def correctionLinear (word : BraidWord n) : Linear (State word) :=
  matrix (states word) correctionEntry

private theorem rationalize_integralRaise (z : State word → Int) :
    rationalize (integralRaise z) = raiseLinear word (rationalize z) := by
  funext t
  simp only [rationalize, integralRaise, raiseLinear, matrix, sum_intCast, Rat.intCast_mul]

private theorem rationalize_signedCorrection (z : State word → Int) :
    rationalize (signedCorrection z) = correctionLinear word (rationalize z) := by
  funext t
  change (((states word).map (fun s => ((List.finRange word.length).map
    (fun i => z s * signedCorrectionCoefficient i s t)).sum)).sum : Rat) =
      ((states word).map (fun s => (z s : Rat) * (correctionEntry s t : Rat))).sum
  rw [sum_intCast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← BasepointSaddle.mul_sum_map, Rat.intCast_mul]
  rfl

private theorem rational_raise_commutator (z : Cochain (State word)) (t : State word) :
    rationalLinear word (raiseLinear word z) t =
      raiseLinear word (rationalLinear word z) t + 2 * correctionLinear word z t := by
  have allInt (v : State word → Int) :
      rationalLinear word (raiseLinear word (rationalize v)) t =
        raiseLinear word (rationalLinear word (rationalize v)) t + 2 * correctionLinear word (rationalize v) t := by
    have eq := congrArg (fun x : Int => (x : Rat)) (integral_raise_commutator v t)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at eq
    change rationalize (signedDifferential (integralRaise v)) t =
      rationalize (integralRaise (signedDifferential v)) t + 2 * rationalize (signedCorrection v) t at eq
    rw [rationalize_signedDifferential, rationalize_integralRaise, rationalize_integralRaise,
      rationalize_signedDifferential, rationalize_signedCorrection] at eq
    exact eq
  obtain ⟨a, nonzero, v, lifted⟩ := clear_denominators (states word) mem_states z
  change rationalize v = scale a z at lifted
  have eq := allInt v
  rw [lifted, (raiseLinear word).map_scale, (rationalLinear word).map_scale,
    (rationalLinear word).map_scale, (raiseLinear word).map_scale, (correctionLinear word).map_scale] at eq
  simp only [scale] at eq
  have commute (b : Rat) : 2 * (a * b) = a * (2 * b) := by
    rw [← Rat.mul_assoc, Rat.mul_comm 2 a, Rat.mul_assoc]
  rw [commute, ← Rat.mul_add] at eq
  have scaled := congrArg (fun x : Rat => a⁻¹ * x) eq
  simpa only [← Rat.mul_assoc, Rat.inv_mul_cancel a nonzero, Rat.one_mul] using scaled

abbrev ReducedCochain (word : BraidWord n) := Cochain (ConcreteCube.State word)

/-- The constant and H coefficients of a reduced cochain modulo `H²`. -/
abbrev TruncatedCochain (word : BraidWord n) := ReducedCochain word × ReducedCochain word

/-- Assemble the marked-1 and marked-X summands of the unreduced cube. -/
def packMarked (u v : ReducedCochain word) : Cochain (State word) := fun s => if s.2 then v s.1 else u s.1

private theorem packMarked_components (z : Cochain (State word)) :
    packMarked (fun s => z (s, false)) (fun s => z (s, true)) = z := by
  funext s
  obtain ⟨s,label⟩ := s
  cases label <;> rfl

private theorem sum_marked_rat (f : State word → Rat) :
    ((states word).map f).sum = ((ConcreteCube.states word).map (fun s => f (s, false))).sum +
      ((ConcreteCube.states word).map (fun s => f (s, true))).sum := by
  change (((ConcreteCube.states word).flatMap (fun s => [(s, false), (s, true)])).map f).sum = _
  generalize ConcreteCube.states word = basis
  induction basis with
  | nil => exact (Rat.zero_add 0).symm
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, ih]
    grind

private theorem matrix_marked (coeff : State word → β → Int) (u v : ReducedCochain word) (t : β) :
    matrix (states word) coeff (packMarked u v) t =
      matrix (ConcreteCube.states word) (fun s => coeff (s, false)) u t +
      matrix (ConcreteCube.states word) (fun s => coeff (s, true)) v t := by
  change ((states word).map (fun s => packMarked u v s * (coeff s t : Rat))).sum = _
  rw [sum_marked_rat]
  rfl

private theorem signedCoefficient_mark_diagonal (s t : ConcreteCube.State word) :
    signedCoefficient (s, false) (t, false) = signedCoefficient (s, true) (t, true) := by
  unfold signedCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have matching : (t, false) ∈ edge i (s, false) ↔ (t, true) ∈ edge i (s, true) := by
    rw [edge_mark_one_iff, (marked_edge i s).mem_iff]
    simp
  by_cases h : (t, false) ∈ edge i (s, false)
  · rw [(edge_nodup i (s, false)).count_of_mem h, (edge_nodup i (s, true)).count_of_mem (matching.mp h)]
  · rw [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem (fun g => h (matching.mpr g))]

private theorem reduced_differential_matrix (u : ReducedCochain word) :
    ReducedScalars.rationalLinear word u =
      matrix (ConcreteCube.states word) (fun s t => signedCoefficient (s, true) (t, true)) u := by
  funext t
  change matrix (states word) signedCoefficient (packMarked zero u) (t, true) = _
  rw [matrix_marked, Linear.map_zero]
  exact Rat.zero_add _

/-- The rational marked-1 to marked-X connecting block. -/
def rationalConnecting (word : BraidWord n) : Linear (ConcreteCube.State word) :=
  matrix (ConcreteCube.states word) (fun s t => signedCoefficient (s, false) (t, true))

/-- The diagonal of label raising changes one unmarked X to 1. -/
def rationalUnmarkedRaise (word : BraidWord n) : Linear (ConcreteCube.State word) :=
  matrix (ConcreteCube.states word) (fun s t => (raisingCircles (s, true) (t, true)).length)

/-- The signed coefficient of H on the reduced cube. -/
def rationalReducedCorrection (word : BraidWord n) : Linear (ConcreteCube.State word) :=
  matrix (ConcreteCube.states word) (fun s t => correctionEntry (s, true) (t, true))

/-- The coefficient of H on a single reduced saddle, with positive
merge sign and negative split sign before the cube sign. -/
def signedReducedCorrectionCoefficient (i : Fin word.length) (s t : ConcreteCube.State word) : Int :=
  CubeSigns.edgeSign s.bits i *
    (if SaddleEnumeration.sameCircle (ConcreteCube.rows word s.bits)
        (BraidCubeDifferential.leftSource word i) (BraidCubeDifferential.rightSource word i)
      then -1 else 1) *
    (if BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.correctionRule i s t
      then 1 else 0)

/-- The matrix coefficient of H on the concrete reduced braid cube. -/
def signedReducedCorrectionEntry (s t : ConcreteCube.State word) : Int :=
  ((List.finRange word.length).map (fun i => signedReducedCorrectionCoefficient i s t)).sum

private theorem correctionEntry_marked (s t : ConcreteCube.State word) :
    correctionEntry (s, true) (t, true) = signedReducedCorrectionEntry s t := by
  unfold correctionEntry signedReducedCorrectionEntry
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [signedCorrectionCoefficient, signedReducedCorrectionCoefficient,
    marked_correctionCoefficient, Bool.true_and]

theorem rationalReducedCorrection_apply (v : ReducedCochain word) (t : ConcreteCube.State word) :
    rationalReducedCorrection word v t = ((ConcreteCube.states word).map
      (fun s => v s * (signedReducedCorrectionEntry s t : Rat))).sum := by
  change ((ConcreteCube.states word).map (fun s => v s * (correctionEntry (s, true) (t, true) : Rat))).sum = _
  simp only [correctionEntry_marked]

theorem rationalDifferential_packMarked (u v : ReducedCochain word) :
    rationalLinear word (packMarked u v) =
      packMarked (ReducedScalars.rationalLinear word u)
        (add (rationalConnecting word u) (ReducedScalars.rationalLinear word v)) := by
  funext s
  obtain ⟨t,label⟩ := s
  change matrix (states word) signedCoefficient (packMarked u v) (t,label) = _
  rw [matrix_marked]
  cases label with
  | false =>
    change ((ConcreteCube.states word).map (fun s => u s * (signedCoefficient (s, false) (t, false) : Rat))).sum +
      ((ConcreteCube.states word).map (fun s => v s * (signedCoefficient (s, true) (t, false) : Rat))).sum =
      ReducedScalars.rationalLinear word u t
    rw [reduced_differential_matrix]
    simp only [signedCoefficient_mark_diagonal, ReducedScalars.signedCoefficient_mark_cross,
      Rat.intCast_zero, Rat.mul_zero, sum_zero_rat, Rat.add_zero]
    rfl
  | true => rw [reduced_differential_matrix v]; rfl

private theorem sum_basis_coordinate (basis : List α) [DecidableEq α] (nd : basis.Nodup)
    (t : α) (member : t ∈ basis) (v : Rat) : (basis.map (fun s => if s = t then v else 0)).sum = v := by
  induction basis with
  | nil => simp at member
  | cons s rest ih =>
    obtain ⟨outside, tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases same : s = t
    · subst s
      have none : rest.map (fun s => if s = t then v else 0) = rest.map (fun _ => 0) := by
        apply List.map_congr_left
        intro s hs
        have ne : s ≠ t := fun eq => outside (eq ▸ hs)
        exact ite_eq_right ne
      rw [ite_eq_left rfl, none, sum_zero_rat, Rat.add_zero]
    · rw [ite_eq_right same, ih tail ((List.mem_cons.mp member).resolve_left (Ne.symm same)), Rat.zero_add]

private theorem raise_packMarked_x (u : ReducedCochain word) :
    raiseLinear word (packMarked zero u) = packMarked u (rationalUnmarkedRaise word u) := by
  funext s
  obtain ⟨t,label⟩ := s
  change matrix (states word) _ (packMarked zero u) (t,label) = _
  simp only [matrix_marked, Linear.map_zero, zero, Rat.zero_add]
  cases label with
  | true => rfl
  | false =>
    change ((ConcreteCube.states word).map (fun s => u s *
      ((raisingCircles (s, true) (t, false)).length : Rat))).sum = u t
    rw [← sum_basis_coordinate (ConcreteCube.states word) (ConcreteCube.states_nodup word) t (ConcreteCube.mem_states t) (u t)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    rw [marked_raising_count]
    by_cases eq : s = t <;> simp [eq, Rat.mul_zero, Rat.mul_one]

private theorem correction_packMarked_x (u : ReducedCochain word) (t : ConcreteCube.State word) :
    correctionLinear word (packMarked zero u) (t, true) = rationalReducedCorrection word u t := by
  change matrix (states word) correctionEntry (packMarked zero u) (t,true) = _
  simp only [matrix_marked, Linear.map_zero, zero, Rat.zero_add]
  rfl

private theorem reduced_commutator (u : ReducedCochain word) (t : ConcreteCube.State word) :
    rationalConnecting word u t + ReducedScalars.rationalLinear word (rationalUnmarkedRaise word u) t =
      rationalUnmarkedRaise word (ReducedScalars.rationalLinear word u) t +
        2 * rationalReducedCorrection word u t := by
  have atX := rational_raise_commutator (packMarked zero u) (t, true)
  rw [raise_packMarked_x, rationalDifferential_packMarked, correction_packMarked_x,
    rationalDifferential_packMarked, (ReducedScalars.rationalLinear word).map_zero,
    (rationalConnecting word).map_zero] at atX
  have sumZero : add zero (ReducedScalars.rationalLinear word u) = ReducedScalars.rationalLinear word u :=
    funext (fun t => Rat.zero_add _)
  rw [sumZero, raise_packMarked_x] at atX
  exact atX

/-- The reduced Bar–Natan differential `d + H δ` modulo `H²`. -/
def truncatedDifferential (word : BraidWord n) (w : TruncatedCochain word) : TruncatedCochain word :=
  (ReducedScalars.rationalLinear word w.1,
    add (ReducedScalars.rationalLinear word w.2) (rationalReducedCorrection word w.1))

/-- Multiplication by H on the constant and linear coefficients. -/
def truncatedMulH (w : TruncatedCochain word) : TruncatedCochain word := (zero, w.1)

theorem truncatedDifferential_mulH (w : TruncatedCochain word) :
    truncatedDifferential word (truncatedMulH w) = truncatedMulH (truncatedDifferential word w) := by
  apply Prod.ext
  · exact (ReducedScalars.rationalLinear word).map_zero
  · change add (ReducedScalars.rationalLinear word w.1) (rationalReducedCorrection word zero) = _
    rw [(rationalReducedCorrection word).map_zero, RationalFiltration.add_zero]
    rfl

/-- The change of basis to the constant and H coefficients. The
marked-X coefficient and the unmarked raise both carry a factor of
one half. -/
def toTruncated (z : Cochain (State word)) : TruncatedCochain word :=
  let u := fun s => z (s, false)
  let v := fun s => z (s, true)
  (u, scale (1 / 2) (sub v (rationalUnmarkedRaise word u)))

/-- Invert the triangular shift and rescale the marked-X coefficient. -/
def fromTruncated (w : TruncatedCochain word) : Cochain (State word) :=
  packMarked w.1 (add (scale 2 w.2) (rationalUnmarkedRaise word w.1))

private theorem half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)

theorem toTruncated_fromTruncated (w : TruncatedCochain word) : toTruncated (fromTruncated w) = w := by
  refine Prod.ext rfl ?_
  funext t
  change (1 / 2 : Rat) * ((2 * w.2 t + rationalUnmarkedRaise word w.1 t) - rationalUnmarkedRaise word w.1 t) = w.2 t
  rw [Rat.add_sub_cancel, ← Rat.mul_assoc, half_mul_two, Rat.one_mul]

theorem fromTruncated_toTruncated (z : Cochain (State word)) : fromTruncated (toTruncated z) = z := by
  let u : ReducedCochain word := fun s => z (s, false)
  let v : ReducedCochain word := fun s => z (s, true)
  have high : add (scale 2 (scale (1 / 2) (sub v (rationalUnmarkedRaise word u))))
      (rationalUnmarkedRaise word u) = v := by
    funext t
    change 2 * ((1 / 2 : Rat) * (v t - rationalUnmarkedRaise word u t)) + rationalUnmarkedRaise word u t = v t
    rw [← Rat.mul_assoc, Rat.mul_comm 2 (1 / 2), half_mul_two, Rat.one_mul, Rat.sub_add_cancel]
  change packMarked u (add (scale 2 (scale (1 / 2) (sub v (rationalUnmarkedRaise word u))))
    (rationalUnmarkedRaise word u)) = z
  rw [high]
  exact packMarked_components z

theorem fromTruncated_add (u v : TruncatedCochain word) :
    fromTruncated (add u.1 v.1, add u.2 v.2) = add (fromTruncated u) (fromTruncated v) := by
  funext s
  obtain ⟨s,label⟩ := s
  cases label with
  | false => rfl
  | true =>
    change 2 * (u.2 s + v.2 s) + rationalUnmarkedRaise word (add u.1 v.1) s =
      (2 * u.2 s + rationalUnmarkedRaise word u.1 s) + (2 * v.2 s + rationalUnmarkedRaise word v.1 s)
    rw [(rationalUnmarkedRaise word).map_add, Rat.mul_add]
    unfold add
    grind

theorem fromTruncated_scale (a : Rat) (u : TruncatedCochain word) :
    fromTruncated (scale a u.1, scale a u.2) = scale a (fromTruncated u) := by
  funext s
  obtain ⟨s,label⟩ := s
  cases label with
  | false => rfl
  | true =>
    change 2 * (a * u.2 s) + rationalUnmarkedRaise word (scale a u.1) s =
      a * (2 * u.2 s + rationalUnmarkedRaise word u.1 s)
    rw [(rationalUnmarkedRaise word).map_scale, ← Rat.mul_assoc 2, Rat.mul_comm 2 a, Rat.mul_assoc, Rat.mul_add]
    rfl

/-- The inverse change of basis intertwines the concrete signed
unreduced differential and the truncated reduced differential. -/
theorem fromTruncated_chain (w : TruncatedCochain word) :
    rationalLinear word (fromTruncated w) = fromTruncated (truncatedDifferential word w) := by
  unfold fromTruncated
  rw [rationalDifferential_packMarked]
  apply congrArg (packMarked (ReducedScalars.rationalLinear word w.1))
  funext t
  change rationalConnecting word w.1 t +
      ReducedScalars.rationalLinear word (add (scale 2 w.2) (rationalUnmarkedRaise word w.1)) t =
    2 * (ReducedScalars.rationalLinear word w.2 t + rationalReducedCorrection word w.1 t) +
      rationalUnmarkedRaise word (ReducedScalars.rationalLinear word w.1) t
  rw [(ReducedScalars.rationalLinear word).map_add, (ReducedScalars.rationalLinear word).map_scale]
  simp only [add, scale, Rat.mul_add]
  have comm := reduced_commutator w.1 t
  calc
    _ = 2 * ReducedScalars.rationalLinear word w.2 t +
        (rationalConnecting word w.1 t + ReducedScalars.rationalLinear word (rationalUnmarkedRaise word w.1) t) := by grind
    _ = _ := by rw [comm]; grind

/-- The change of basis is a chain isomorphism over the rationals. -/
theorem toTruncated_chain (z : Cochain (State word)) :
    toTruncated (rationalLinear word z) = truncatedDifferential word (toTruncated z) := by
  have h := fromTruncated_chain (toTruncated z)
  rw [fromTruncated_toTruncated] at h
  have compare := congrArg toTruncated h
  rwa [toTruncated_fromTruncated] at compare

theorem toTruncated_zero : toTruncated (zero : Cochain (State word)) = (zero, zero) := by
  refine Prod.ext rfl ?_
  change scale (1 / 2) (sub zero (rationalUnmarkedRaise word zero)) = zero
  rw [(rationalUnmarkedRaise word).map_zero]
  funext t
  simp [scale, sub, zero, Rat.sub_self, Rat.mul_zero]

theorem truncatedDifferential_square (w : TruncatedCochain word) :
    truncatedDifferential word (truncatedDifferential word w) = (zero, zero) := by
  have h := congrArg toTruncated (rationalDifferential_square (fromTruncated w))
  change toTruncated (rationalLinear word (rationalLinear word (fromTruncated w))) =
    toTruncated (zero : Cochain (State word)) at h
  rwa [toTruncated_chain, toTruncated_chain, toTruncated_fromTruncated, toTruncated_zero] at h

/-- A reduced rational cochain lifts to an unreduced cycle precisely
when it is closed and its signed H correction is a boundary. -/
theorem rational_cycle_lift_iff (u : ReducedCochain word) :
    (∃ z, rationalLinear word z = zero ∧ (∀ t, z (t, false) = u t)) ↔
    ReducedScalars.rationalLinear word u = zero ∧
      ∃ v, ReducedScalars.rationalLinear word v = rationalReducedCorrection word u := by
  constructor
  · rintro ⟨z, closed, constant⟩
    have low : (toTruncated z).1 = u := funext constant
    have both := toTruncated_chain z
    rw [closed, toTruncated_zero] at both
    change (zero, zero) = (ReducedScalars.rationalLinear word (toTruncated z).1,
      add (ReducedScalars.rationalLinear word (toTruncated z).2)
        (rationalReducedCorrection word (toTruncated z).1)) at both
    rw [low] at both
    have linearTerm := congrArg Prod.snd both.symm
    refine ⟨congrArg Prod.fst both.symm, RationalFiltration.neg (toTruncated z).2, ?_⟩
    rw [(ReducedScalars.rationalLinear word).map_neg]
    funext t
    have cancel := congrFun linearTerm t
    change ReducedScalars.rationalLinear word (toTruncated z).2 t + rationalReducedCorrection word u t = 0 at cancel
    change -ReducedScalars.rationalLinear word (toTruncated z).2 t = rationalReducedCorrection word u t
    have shifted := congrArg (fun x : Rat => -ReducedScalars.rationalLinear word (toTruncated z).2 t + x) cancel
    simpa [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] using shifted.symm
  · rintro ⟨closed, v, boundary⟩
    let w : TruncatedCochain word := (u, RationalFiltration.neg v)
    have dZero : truncatedDifferential word w = (zero, zero) := by
      refine Prod.ext closed ?_
      change add (ReducedScalars.rationalLinear word (RationalFiltration.neg v)) (rationalReducedCorrection word u) = zero
      rw [(ReducedScalars.rationalLinear word).map_neg, boundary]
      funext t
      exact Rat.neg_add_cancel _
    have fromZero : fromTruncated ((zero, zero) : TruncatedCochain word) = zero :=
      toTruncated_zero (word := word) ▸ fromTruncated_toTruncated zero
    exact ⟨fromTruncated w, (fromTruncated_chain w).trans (dZero ▸ fromZero), fun _ => rfl⟩

/-- The signed H coefficient anticommutes with the ordinary rational
reduced differential. -/
theorem reducedCorrection_anticommutes (u : ReducedCochain word) :
    add (ReducedScalars.rationalLinear word (rationalReducedCorrection word u))
      (rationalReducedCorrection word (ReducedScalars.rationalLinear word u)) = zero := by
  have atH := congrArg Prod.snd (truncatedDifferential_square (u, zero))
  change add (ReducedScalars.rationalLinear word
      (add (ReducedScalars.rationalLinear word zero) (rationalReducedCorrection word u)))
    (rationalReducedCorrection word (ReducedScalars.rationalLinear word u)) = zero at atH
  have leftZero : add zero (rationalReducedCorrection word u) = rationalReducedCorrection word u :=
    funext (fun t => Rat.zero_add _)
  rwa [(ReducedScalars.rationalLinear word).map_zero, leftZero] at atH

/-- The two H coefficients carry the two marked quantum shifts. -/
def TruncatedSupportedIn (degree : Int × Int) (w : TruncatedCochain word) : Prop :=
  (∀ s, bidegree (s, false) ≠ degree → w.1 s = 0) ∧
  (∀ s, bidegree (s, true) ≠ degree → w.2 s = 0)

private theorem raising_from_constant_preserves {s t : ConcreteCube.State word} {circle : List Vertex}
    (member : circle ∈ raisingCircles (s, true) (t, true)) : bidegree (t, true) = bidegree (s, false) := by
  have raised := raisingCircle_bidegree member
  rw [bidegree_eq_shiftMarked (s, true)] at raised
  rw [bidegree_eq_shiftMarked (s, false), raised]
  refine Prod.ext rfl ?_
  change s.bidegree.2 + -1 + 2 = s.bidegree.2 + 1
  omega

private theorem unmarkedRaise_supported {q : Int × Int} {u : ReducedCochain word}
    (support : ∀ s, bidegree (s, false) ≠ q → u s = 0)
    (t : ConcreteCube.State word) (away : bidegree (t, true) ≠ q) : rationalUnmarkedRaise word u t = 0 := by
  change ((ConcreteCube.states word).map (fun s => u s * ((raisingCircles (s, true) (t, true)).length : Rat))).sum = 0
  have vanish (s : ConcreteCube.State word) : u s * ((raisingCircles (s, true) (t, true)).length : Rat) = 0 := by
    by_cases empty : raisingCircles (s, true) (t, true) = []
    · simp [empty, Rat.mul_zero]
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ empty
      have different : bidegree (s, false) ≠ q := fun same => away ((raising_from_constant_preserves hc).trans same)
      rw [support s different, Rat.zero_mul]
  simp only [vanish, sum_zero_rat]

/-- The inverse change of basis preserves both homological and quantum degrees. -/
theorem fromTruncated_supported {q : Int × Int} {w : TruncatedCochain word} (support : TruncatedSupportedIn q w) :
    ∀ t, bidegree t ≠ q → fromTruncated w t = 0 := by
  rintro ⟨t,label⟩ away
  cases label with
  | false => exact support.1 t away
  | true =>
    change 2 * w.2 t + rationalUnmarkedRaise word w.1 t = 0
    rw [support.2 t away, unmarkedRaise_supported support.1 t away, Rat.mul_zero, Rat.zero_add]

/-- The comparison sends homogeneous unreduced cochains to homogeneous
cochains in the truncated model with its marked grading shifts. -/
theorem toTruncated_supported {q : Int × Int} {z : Cochain (State word)}
    (support : ∀ t, bidegree t ≠ q → z t = 0) : TruncatedSupportedIn q (toTruncated z) := by
  have constant : ∀ s, bidegree (s, false) ≠ q → z (s, false) = 0 := fun s => support (s, false)
  refine ⟨constant, fun t away => ?_⟩
  change (1 / 2 : Rat) * (z (t, true) - rationalUnmarkedRaise word (fun s => z (s, false)) t) = 0
  rw [support (t, true) away, unmarkedRaise_supported constant t away, Rat.sub_self, Rat.mul_zero]

end Jones.Khovanov.UnreducedCube
