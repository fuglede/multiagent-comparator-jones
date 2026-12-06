import Proofs.EKTClaspShiftPatterns
import Proofs.SparseLaurentMergeSystems

/-! A finite disjunction of affine shift equations for all three net
twists, at fixed sites, tangle boxes, and a choice of parity. -/

namespace Jones.EKT

open SparseLaurent Lean.Grind

theorem claspSpectralWeight_eq_of_parity (a b c w a' b' c' w' : Int)
    (ha : a%2 = a'%2) (hb : b%2 = b'%2) (hc : c%2 = c'%2) (hw : w%2 = w'%2) :
    claspSpectralWeight a b c w = claspSpectralWeight a' b' c' w' := by
  have parity (u v : Int) (h : u%2 = v%2) : Khovanov.paritySign u = Khovanov.paritySign v := by
    simp only [Khovanov.paritySign, h]
  funext term
  cases term with
  | none => exact congrArg Neg.neg (parity w w' hw)
  | some term =>
    rcases term with ⟨p,q,r⟩
    change (if p then Khovanov.paritySign a else 1) * (if q then Khovanov.paritySign b else 1) *
      (if r then Khovanov.paritySign c else 1) =
      (if p then Khovanov.paritySign a' else 1) * (if q then Khovanov.paritySign b' else 1) *
      (if r then Khovanov.paritySign c' else 1)
    rw [parity a a' ha, parity b b' hb, parity c c' hc]

private def spectralSummands (clasp : TripleTwistClasp)
    (weights : ClaspSpectralTerm → Int) : List (ShiftedSummand ClaspSpectralTerm) :=
  claspSpectralTerms.map fun term => ⟨term, addShift [] (clasp.numerator term) 0 (weights term)⟩

private def spectralRank : ClaspSpectralTerm → Nat
  | none => 0
  | some (p,q,r) => 1 + 4*p.toNat + 2*q.toNat + r.toNat

private theorem spectralSummands_coefficient (clasp : TripleTwistClasp)
    (shifts weights : ClaspSpectralTerm → Int) (e : Int) :
    summandCoefficient (spectralSummands clasp weights) shifts e =
      shiftedCoefficient claspSpectralTerms clasp.numerator shifts weights e := by
  unfold summandCoefficient shiftedCoefficient spectralSummands
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro term _
  change coefficient (addShift [] (clasp.numerator term) 0 (weights term)) (e-shifts term) = _
  rw [coefficient_addShift]
  simp [coefficient]

/-- The arguments select the parities of the three twists and the
normalizing writhe. Each system constrains the variable spectral shifts. -/
def TripleTwistClasp.shiftSystemsWith (clasp : TripleTwistClasp) (a b c w : Int)
    (keep : List (ShiftEquation ClaspSpectralTerm) → Bool)
    (implied : List (ShiftEquation ClaspSpectralTerm) → ShiftEquation ClaspSpectralTerm → Bool) :
    List (List (ShiftEquation ClaspSpectralTerm)) :=
  let terms := spectralSummands clasp (claspSpectralWeight a b c w)
  zeroSystemsWith spectralRank keep implied terms.length [] terms

def TripleTwistClasp.shiftSystems (clasp : TripleTwistClasp) (a b c w : Int)
    (keep : List (ShiftEquation ClaspSpectralTerm) → Bool) : List (List (ShiftEquation ClaspSpectralTerm)) :=
  clasp.shiftSystemsWith a b c w keep (fun _ _ => false)

private theorem unit_iff_spectral_vanishes (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      ∀ e, shiftedCoefficient claspSpectralTerms clasp.numerator
        (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe)
        (claspSpectralWeight (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe) e = 0 := by
  have bounds := shiftedSupportBounds_sound claspSpectralTerms clasp.numerator
  exact (clasp.unit_iff_check left middle right writhe _ _ bounds).trans (checkShiftedSum_iff _ _ _ _ bounds)

/-- Unit Jones is equivalent to satisfying a system of shift equations from
the corresponding parity class. No net twist is fixed by the test. -/
theorem TripleTwistClasp.unit_iff_shiftSystemsWith (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe a b c w : Int)
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2) (hw : writhe % 2 = w%2)
    (keep : List (ShiftEquation ClaspSpectralTerm) → Bool)
    (implied : List (ShiftEquation ClaspSpectralTerm) → ShiftEquation ClaspSpectralTerm → Bool)
    (implied_sound : ∀ eqs, (∀ eq ∈ eqs, eq.Holds
      (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe)) →
      ∀ eq, implied eqs eq = true → eq.Holds
        (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe))
    (keep_sound : coefficient (clasp.normalized left middle right writhe) = oneCoefficient →
      ∀ eqs, (∀ eq ∈ eqs, eq.Holds
      (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe)) →
        keep eqs = true) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      ∃ eqs ∈ clasp.shiftSystemsWith a b c w keep implied, ∀ eq ∈ eqs, eq.Holds
        (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe) := by
  let shifts := claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe
  let terms := spectralSummands clasp (claspSpectralWeight a b c w)
  have equivalent (prune : List (ShiftEquation ClaspSpectralTerm) → Bool)
      (valid : ∀ eqs, (∀ eq ∈ eqs, eq.Holds shifts) → prune eqs = true) :
      coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
        ∃ eqs ∈ zeroSystemsWith spectralRank prune implied terms.length [] terms, ∀ eq ∈ eqs, eq.Holds shifts := by
    rw [unit_iff_spectral_vanishes]
    rw [claspSpectralWeight_eq_of_parity _ _ _ _ _ _ _ _ ha hb hc hw]
    rw [zeroSystemsWith_iff spectralRank prune implied shifts valid implied_sound terms.length [] terms (Nat.le_refl _)]
    simp [terms, shifts, spectralSummands_coefficient]
  constructor
  · intro unit
    exact (equivalent keep (keep_sound unit)).mp unit
  · rintro ⟨eqs, mem, holds⟩
    have included : eqs ∈ zeroSystemsWith spectralRank (fun _ => true) implied terms.length [] terms :=
      zeroSystemsWith_subset spectralRank (fun _ _ => rfl) implied terms.length [] terms mem
    exact (equivalent (fun _ => true) (fun _ _ => rfl)).mpr ⟨eqs,included,holds⟩

theorem TripleTwistClasp.unit_iff_shiftSystems (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe a b c w : Int)
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2) (hw : writhe % 2 = w%2)
    (keep : List (ShiftEquation ClaspSpectralTerm) → Bool)
    (keep_sound : coefficient (clasp.normalized left middle right writhe) = oneCoefficient →
      ∀ eqs, (∀ eq ∈ eqs, eq.Holds
      (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe)) →
        keep eqs = true) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      ∃ eqs ∈ clasp.shiftSystems a b c w keep, ∀ eq ∈ eqs, eq.Holds
        (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe) :=
  clasp.unit_iff_shiftSystemsWith left middle right writhe a b c w ha hb hc hw keep _
    (by simp) keep_sound

/-- An affine equation in the three net twists, with the writhe fixed. -/
structure TwistEquation where
  first : Int
  second : Int
  third : Int
  constant : Int
  deriving BEq, Repr

def TwistEquation.value (row : TwistEquation) (a b c : Int) : Int :=
  row.first*a + row.second*b + row.third*c + row.constant

private def shiftForm (writhe : Int) : ClaspSpectralTerm → TwistEquation
  | none => ⟨0,0,0,3*writhe⟩
  | some (p,q,r) => ⟨if p then -3 else 1, if q then -3 else 1, if r then -3 else 1, 0⟩

private theorem shiftForm_value (a b c writhe : Int) (term : ClaspSpectralTerm) :
    (shiftForm writhe term).value a b c = claspSpectralShift a b c writhe term := by
  cases term with
  | none => simp [shiftForm, TwistEquation.value, claspSpectralShift]
  | some term =>
    rcases term with ⟨p,q,r⟩
    cases p <;> cases q <;> cases r <;> simp [shiftForm, TwistEquation.value, claspSpectralShift] <;> rfl

def claspEquationRow (writhe : Int) (equation : ShiftEquation ClaspSpectralTerm) : TwistEquation :=
  let right := shiftForm writhe equation.right
  let left := shiftForm writhe equation.left
  ⟨right.first-left.first, right.second-left.second, right.third-left.third,
    right.constant-left.constant-equation.offset⟩

theorem claspEquationRow_iff (a b c writhe : Int) (equation : ShiftEquation ClaspSpectralTerm) :
    (claspEquationRow writhe equation).value a b c = 0 ↔
      equation.Holds (claspSpectralShift a b c writhe) := by
  unfold ShiftEquation.Holds
  rw [← shiftForm_value, ← shiftForm_value]
  simp only [claspEquationRow, TwistEquation.value]
  grind

private def eliminate (column : TwistEquation → Int) (pivot row : TwistEquation) : TwistEquation :=
  let p := column pivot
  let r := column row
  ⟨p*row.first-r*pivot.first, p*row.second-r*pivot.second,
    p*row.third-r*pivot.third, p*row.constant-r*pivot.constant⟩

private theorem eliminate_value (column : TwistEquation → Int) (pivot row : TwistEquation)
    (a b c : Int) :
    (eliminate column pivot row).value a b c =
      column pivot * row.value a b c - column row * pivot.value a b c := by
  simp only [eliminate, TwistEquation.value]
  grind

private def eliminateColumn (column : TwistEquation → Int) (rows : List TwistEquation) :
    List TwistEquation :=
  match rows.find? (fun row => column row != 0) with
  | none => rows
  | some pivot => rows.map (eliminate column pivot)

private theorem eliminateColumn_sound (column : TwistEquation → Int) (rows : List TwistEquation)
    (a b c : Int) (holds : ∀ row ∈ rows, row.value a b c = 0) :
    ∀ row ∈ eliminateColumn column rows, row.value a b c = 0 := by
  unfold eliminateColumn
  split
  · exact holds
  · rename_i pivot found
    have pivot_zero := holds pivot (List.mem_of_find?_eq_some found)
    intro row included
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp included
    rw [eliminate_value, holds source member, pivot_zero, Int.mul_zero, Int.mul_zero, Int.sub_zero]

private def nonContradictoryRow (row : TwistEquation) : Bool :=
  row.first != 0 || row.second != 0 || row.third != 0 || row.constant == 0

/-- Eliminate variables using integer multiples of the equations, then
reject any equation asserting that a nonzero constant vanishes. -/
def keepClaspEquations (writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm)) : Bool :=
  let rows := equations.map (claspEquationRow writhe)
  let reduced := eliminateColumn TwistEquation.third
    (eliminateColumn TwistEquation.second (eliminateColumn TwistEquation.first rows))
  reduced.all nonContradictoryRow

theorem keepClaspEquations_sound (a b c writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm))
    (holds : ∀ eq ∈ equations, eq.Holds (claspSpectralShift a b c writhe)) :
    keepClaspEquations writhe equations = true := by
  have initial : ∀ row ∈ equations.map (claspEquationRow writhe), row.value a b c = 0 := by
    intro row included
    obtain ⟨eq, member, rfl⟩ := List.mem_map.mp included
    exact (claspEquationRow_iff _ _ _ _ _).mpr (holds eq member)
  have reduced := eliminateColumn_sound TwistEquation.third _ a b c
    (eliminateColumn_sound TwistEquation.second _ a b c
      (eliminateColumn_sound TwistEquation.first _ a b c initial))
  apply List.all_eq_true.mpr
  intro row member
  have zero := reduced row member
  simp only [nonContradictoryRow, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  unfold TwistEquation.value at zero
  by_cases h₁ : row.first = 0
  · by_cases h₂ : row.second = 0
    · by_cases h₃ : row.third = 0
      · simp_all
      · exact Or.inl (Or.inr h₃)
    · exact Or.inl (Or.inl (Or.inr h₂))
  · exact Or.inl (Or.inl (Or.inl h₁))

private theorem value_mod_two_congr (row : TwistEquation) (a b c a' b' c' : Int)
    (ha : a%2 = a'%2) (hb : b%2 = b'%2) (hc : c%2 = c'%2) :
    row.value a b c % 2 = row.value a' b' c' % 2 := by
  have mul (k u v : Int) (h : u%2 = v%2) : (k*u)%2 = (k*v)%2 := by
    rw [Int.mul_emod k u 2, Int.mul_emod k v 2, h]
  have add {u v u' v' : Int} (hu : u%2 = u'%2) (hv : v%2 = v'%2) :
      (u+v)%2 = (u'+v')%2 := by
    rw [Int.add_emod u v 2, Int.add_emod u' v' 2, hu, hv]
  exact add (add (add (mul row.first _ _ ha) (mul row.second _ _ hb)) (mul row.third _ _ hc)) rfl

/-- Reject shift equations incompatible with the selected parity or with
integer elimination of the three net twists. -/
def keepClaspParityEquations (a b c writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm)) : Bool :=
  (equations.all fun eq => (claspEquationRow writhe eq).value a b c % 2 == 0) &&
    keepClaspEquations writhe equations

theorem keepClaspParityEquations_sound (a b c a' b' c' writhe : Int)
    (equations : List (ShiftEquation ClaspSpectralTerm))
    (ha : a%2 = a'%2) (hb : b%2 = b'%2) (hc : c%2 = c'%2)
    (holds : ∀ eq ∈ equations, eq.Holds (claspSpectralShift a b c writhe)) :
    keepClaspParityEquations a' b' c' writhe equations = true := by
  rw [keepClaspParityEquations, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, keepClaspEquations_sound a b c writhe equations holds⟩
  intro eq member
  rw [beq_iff_eq, ← value_mod_two_congr _ _ _ _ _ _ _ ha hb hc,
    (claspEquationRow_iff _ _ _ _ _).mpr (holds eq member)]
  decide

/-- Determinant of the three rows of coefficients. -/
def TwistEquation.determinant (r s t : TwistEquation) : Int :=
  r.first * (s.second*t.third-s.third*t.second) -
    r.second * (s.first*t.third-s.third*t.first) +
    r.third * (s.first*t.second-s.second*t.first)

/-- Cramer's rule with integer quotients. A nonintegral solution can be
discarded by substituting the returned triple in the equations. -/
def TwistEquation.intersection? (r s t : TwistEquation) : Option (Int × Int × Int) :=
  let d := r.determinant s t
  if d = 0 then none
  else some
    (({r with first := -r.constant} : TwistEquation).determinant
      {s with first := -s.constant} {t with first := -t.constant} / d,
     ({r with second := -r.constant} : TwistEquation).determinant
      {s with second := -s.constant} {t with second := -t.constant} / d,
     ({r with third := -r.constant} : TwistEquation).determinant
      {s with third := -s.constant} {t with third := -t.constant} / d)

theorem TwistEquation.intersection_of_holds (r s t : TwistEquation) (a b c : Int)
    (independent : r.determinant s t ≠ 0)
    (hr : r.value a b c = 0) (hs : s.value a b c = 0) (ht : t.value a b c = 0) :
    r.intersection? s t = some (a,b,c) := by
  have rhs (row : TwistEquation) (h : row.value a b c = 0) :
      -row.constant = row.first*a + row.second*b + row.third*c := by
    unfold TwistEquation.value at h
    omega
  have first : ({r with first := -r.constant} : TwistEquation).determinant
      {s with first := -s.constant} {t with first := -t.constant} = r.determinant s t*a := by
    simp only [TwistEquation.determinant, rhs r hr, rhs s hs, rhs t ht]
    grind
  have second : ({r with second := -r.constant} : TwistEquation).determinant
      {s with second := -s.constant} {t with second := -t.constant} = r.determinant s t*b := by
    simp only [TwistEquation.determinant, rhs r hr, rhs s hs, rhs t ht]
    grind
  have third : ({r with third := -r.constant} : TwistEquation).determinant
      {s with third := -s.constant} {t with third := -t.constant} = r.determinant s t*c := by
    simp only [TwistEquation.determinant, rhs r hr, rhs s hs, rhs t ht]
    grind
  simp only [TwistEquation.intersection?, ite_eq_right independent, first, second, third,
    Int.mul_ediv_cancel_left _ independent]

private def reduceRow (column : TwistEquation → Int) (state : List TwistEquation × TwistEquation) :
    List TwistEquation × TwistEquation :=
  let (rows,query) := state
  match rows.find? (fun row => column row != 0) with
  | none => state
  | some pivot => (rows.map (eliminate column pivot), eliminate column pivot query)

private theorem reduceRow_sound (column : TwistEquation → Int)
    (state : List TwistEquation × TwistEquation) (a b c : Int)
    (hold : ∀ row ∈ state.1, row.value a b c = 0) :
    (∀ row ∈ (reduceRow column state).1, row.value a b c = 0) ∧
      ((reduceRow column state).2.value a b c = 0 ↔ state.2.value a b c = 0) := by
  rcases state with ⟨rows,query⟩
  unfold reduceRow
  dsimp only
  split
  · exact ⟨hold,Iff.rfl⟩
  · rename_i pivot found
    have pivot_zero := hold pivot (List.mem_of_find?_eq_some found)
    have tested := List.find?_some (p := fun row => column row != 0) found
    have nonzero : column pivot ≠ 0 := bne_iff_ne.mp tested
    constructor
    · intro row member
      obtain ⟨source, included, rfl⟩ := List.mem_map.mp member
      rw [eliminate_value, hold source included, pivot_zero, Int.mul_zero, Int.mul_zero, Int.sub_zero]
    · rw [eliminate_value, pivot_zero, Int.mul_zero, Int.sub_zero, Int.mul_eq_zero]
      simp [nonzero]

/-- Test whether integer elimination of a proposed equation gives zero
using the rows of the existing system. -/
def impliedClaspEquation (writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm))
    (query : ShiftEquation ClaspSpectralTerm) : Bool :=
  let state := (equations.map (claspEquationRow writhe), claspEquationRow writhe query)
  let result := reduceRow TwistEquation.third
    (reduceRow TwistEquation.second (reduceRow TwistEquation.first state))
  let row := result.2
  row.first == 0 && row.second == 0 && row.third == 0 && row.constant == 0

theorem impliedClaspEquation_sound (a b c writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm))
    (holds : ∀ eq ∈ equations, eq.Holds (claspSpectralShift a b c writhe))
    (query : ShiftEquation ClaspSpectralTerm) (implied : impliedClaspEquation writhe equations query = true) :
    query.Holds (claspSpectralShift a b c writhe) := by
  let state := (equations.map (claspEquationRow writhe), claspEquationRow writhe query)
  have ss (row : TwistEquation) (member : row ∈ state.1) : row.value a b c = 0 := by
    obtain ⟨eq, born, rfl⟩ := List.mem_map.mp member
    exact (claspEquationRow_iff _ _ _ _ _).mpr (holds eq born)
  have first := reduceRow_sound TwistEquation.first state a b c ss
  have second := reduceRow_sound TwistEquation.second _ a b c first.1
  have third := reduceRow_sound TwistEquation.third _ a b c second.1
  let row := (reduceRow TwistEquation.third
    (reduceRow TwistEquation.second (reduceRow TwistEquation.first state))).2
  change (row.first == 0 && row.second == 0 && row.third == 0 && row.constant == 0) = true at implied
  simp only [Bool.and_eq_true, beq_iff_eq] at implied
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,hc⟩ := implied
  have zero : row.value a b c = 0 := by simp [TwistEquation.value,hx,hy,hz,hc]
  exact (claspEquationRow_iff _ _ _ _ _).mp (first.2.mp (second.2.mp (third.2.mp zero)))

private def hasCoefficients (row : TwistEquation) : Bool :=
  row.first != 0 || row.second != 0 || row.third != 0

private def independentPair (r s : TwistEquation) : Bool :=
  r.first*s.second != r.second*s.first ||
    r.first*s.third != r.third*s.first || r.second*s.third != r.third*s.second

/-- Find a point from three independent rows when their coefficient
vectors span three dimensions. The quotients are checked by the caller. -/
def TwistEquation.intersectionOfRows? (rows : List TwistEquation) : Option (Int × Int × Int) :=
  match rows.find? hasCoefficients with
  | none => none
  | some first =>
    match rows.find? (independentPair first) with
    | none => none
    | some second => rows.findSome? (first.intersection? second)

theorem TwistEquation.intersectionOfRows_eq (rows : List TwistEquation) (point : Int × Int × Int)
    (a b c : Int) (found : intersectionOfRows? rows = some point)
    (holds : ∀ row ∈ rows, row.value a b c = 0) : point = (a,b,c) := by
  cases p : rows.find? hasCoefficients with
  | none => simp [intersectionOfRows?, p] at found
  | some first =>
    cases q : rows.find? (independentPair first) with
    | none => simp [intersectionOfRows?, p, q] at found
    | some second =>
      simp only [intersectionOfRows?, p, q] at found
      obtain ⟨third, member, candidate⟩ := List.exists_of_findSome?_eq_some found
      have independent : first.determinant second third ≠ 0 := by
        intro zero
        simp [intersection?, zero] at candidate
      rw [intersection_of_holds first second third a b c independent
        (holds _ (List.mem_of_find?_eq_some p)) (holds _ (List.mem_of_find?_eq_some q))
        (holds _ member)] at candidate
      exact (Option.some.inj candidate).symm

private def spectralTable (clasp : TripleTwistClasp) : Array Polynomial :=
  (claspSpectralTerms.map clasp.numerator).toArray

private def tableEntry (table : Array Polynomial) (term : ClaspSpectralTerm) : Polynomial :=
  table[spectralRank term]!

private theorem tableEntry_eq (clasp : TripleTwistClasp) :
    tableEntry (spectralTable clasp) = clasp.numerator := by
  funext term
  cases term with
  | none => rfl
  | some term =>
    rcases term with ⟨p,q,r⟩
    cases p <;> cases q <;> cases r <;> rfl

private def keepUnitEquations (polys : ClaspSpectralTerm → Polynomial)
    (lo hi a b c writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm)) : Bool :=
  if keepClaspParityEquations a b c writhe equations then
    let rows := equations.map (claspEquationRow writhe)
    match TwistEquation.intersectionOfRows? rows with
    | none => true
    | some (x,y,z) =>
      x%2 == a%2 && y%2 == b%2 && z%2 == c%2 &&
        rows.all (fun row => row.value x y z == 0) &&
          checkShiftedSum claspSpectralTerms polys (claspSpectralShift x y z writhe)
            (claspSpectralWeight x y z writhe) lo hi
  else false

private theorem keepUnitEquations_sound (polys : ClaspSpectralTerm → Polynomial)
    (lo hi a b c a' b' c' writhe : Int) (equations : List (ShiftEquation ClaspSpectralTerm))
    (ha : a%2 = a'%2) (hb : b%2 = b'%2) (hc : c%2 = c'%2)
    (holds : ∀ eq ∈ equations, eq.Holds (claspSpectralShift a b c writhe))
    (unit : checkShiftedSum claspSpectralTerms polys (claspSpectralShift a b c writhe)
      (claspSpectralWeight a b c writhe) lo hi = true) :
    keepUnitEquations polys lo hi a' b' c' writhe equations = true := by
  have parity := keepClaspParityEquations_sound a b c a' b' c' writhe equations ha hb hc holds
  have allRows (row : TwistEquation) (mem : row ∈ equations.map (claspEquationRow writhe)) :
      row.value a b c = 0 := by
    obtain ⟨eq, included, rfl⟩ := List.mem_map.mp mem
    exact (claspEquationRow_iff _ _ _ _ _).mpr (holds eq included)
  have allRowsCheck : (equations.map (claspEquationRow writhe)).all
      (fun row => row.value a b c == 0) = true :=
    List.all_eq_true.mpr (fun row mem => beq_iff_eq.mpr (allRows row mem))
  rw [keepUnitEquations, ite_eq_left parity]
  dsimp only
  split
  · rfl
  · rename_i x y z found
    have same := TwistEquation.intersectionOfRows_eq _ (x,y,z) a b c found allRows
    obtain ⟨rfl,rest⟩ := Prod.mk.inj same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
    simp [ha, hb, hc, allRowsCheck, unit]

/-- Reject inconsistent systems, and test the Laurent sum directly when
three independent equations determine all three net twists. -/
def TripleTwistClasp.unitShiftSystems (clasp : TripleTwistClasp) (a b c writhe : Int) :
    List (List (ShiftEquation ClaspSpectralTerm)) :=
  let table := spectralTable clasp
  let polys := tableEntry table
  let bounds := shiftedSupportBounds claspSpectralTerms polys
  clasp.shiftSystemsWith a b c writhe (keepUnitEquations polys bounds.1 bounds.2 a b c writhe)
    (impliedClaspEquation writhe)

theorem TripleTwistClasp.unit_iff_unitShiftSystems (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe a b c : Int)
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      ∃ eqs ∈ clasp.unitShiftSystems a b c writhe, ∀ eq ∈ eqs, eq.Holds
        (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe) := by
  simp only [unitShiftSystems, tableEntry_eq]
  apply clasp.unit_iff_shiftSystemsWith left middle right writhe a b c writhe ha hb hc rfl
    _ _ (impliedClaspEquation_sound _ _ _ _)
  intro unit equations holds
  exact keepUnitEquations_sound _ _ _ _ _ _ _ _ _ _ equations ha hb hc holds
    ((clasp.unit_iff_check _ _ _ _ _ _
      (shiftedSupportBounds_sound claspSpectralTerms clasp.numerator)).mp unit)

end Jones.EKT
