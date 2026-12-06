import Proofs.PackedMatchingArithmetic
import Proofs.MatchingTable5
import Proofs.BoundaryMatchingTransfer
import Proofs.TwoPassJonesEvaluation

/-!
# Jones evaluation through a verified matching model

A backward array recurrence keeps one scalar for each boundary matching.
Each crossing is scaled by sixteen and each boundary weight by a power of
four, so the evaluator at bracket parameter two uses only integers.
-/

namespace Jones.BoundaryMatchingTransfer

open SparseLaurent ExactEvaluator

private def smoothingStates : BraidWord n → List (List (Smoothing n) × Int)
  | [] => [([], 0)]
  | c :: w =>
    (smoothingStates w).flatMap fun (rs, weight) =>
      [((c.index, false) :: rs, weight), ((c.index, true) :: rs, weight - 2 * c.sign.exponent)]

private theorem bracketStates_smoothingStates (w : BraidWord n) :
    bracketStates w =
      (smoothingStates w).map fun (rs, weight) =>
        (smoothingRows rs, weight + Khovanov.writhe w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [bracketStates, ih, smoothingStates, List.flatMap_map, List.map_flatMap,
      List.map_cons, List.map_nil, Khovanov.writhe, List.sum_cons, smoothingRows, Smoothing.routing,
      Bool.false_eq_true, ite_false, ite_true]
    congr 1
    funext p
    obtain ⟨rs, weight⟩ := p
    simp only [Prod.mk.injEq, List.cons.injEq, true_and]
    constructor <;> (try simp only [and_true]) <;> omega

private abbrev loop : Rat := -17/4

private def stateValue (model : Model n M) (m : M) (state : List (Smoothing n) × Int) : Rat :=
  (2 : Rat) ^ state.2 * loop ^ model.count m state.1

private def weightedSum (model : Model n M) (m : M) (w : BraidWord n) : Rat :=
  ((smoothingStates w).map (stateValue model m)).sum

private def cupWeight (s : Sign) : Rat := (2 : Rat) ^ (-2 * s.exponent)

private theorem stateValue_vertical (model : Model n M)
    (vertical : ∀ m i, model.appendSmoothing m (i, false) = (0, m))
    (m : M) (i : Fin n) (rs : List (Smoothing n)) (s : Int) :
    stateValue model m ((i, false) :: rs, s) = stateValue model m (rs, s) := by
  simp [stateValue, Model.count, vertical]

private theorem stateValue_cap (model : Model n M) (m : M) (c : Crossing n)
    (rs : List (Smoothing n)) (s : Int) :
    stateValue model m ((c.index, true) :: rs, s - 2 * c.sign.exponent) =
      let step := model.appendSmoothing m (c.index, true)
      cupWeight c.sign * loop ^ step.1 * stateValue model step.2 (rs, s) := by
  let step := model.appendSmoothing m (c.index, true)
  change (2 : Rat) ^ (s - 2 * c.sign.exponent) * loop ^ (step.1 + model.count step.2 rs) =
    cupWeight c.sign * loop ^ step.1 * ((2 : Rat) ^ s * loop ^ model.count step.2 rs)
  rw [show s - 2 * c.sign.exponent = s + (-2 * c.sign.exponent) by omega,
    Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Lean.Grind.Semiring.pow_add, cupWeight]
  grind

private theorem weightedSum_cons (model : Model n M)
    (vertical : ∀ m i, model.appendSmoothing m (i, false) = (0, m))
    (m : M) (c : Crossing n) (w : BraidWord n) :
    weightedSum model m (c :: w) =
      let step := model.appendSmoothing m (c.index, true)
      weightedSum model m w + cupWeight c.sign * loop ^ step.1 * weightedSum model step.2 w := by
  simp only [weightedSum, smoothingStates, List.map_flatMap]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero, Rat.add_zero]
  | cons state states ih =>
    obtain ⟨rs, s⟩ := state
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, stateValue_vertical model vertical, stateValue_cap model] at ih ⊢
    grind

private theorem scale_bracketStates (model : Model n M) (w : BraidWord n) :
    loop * ((bracketStates w).map fun (rows, s) => (2 : Rat)^s * loop^(componentCount rows - 1)).sum =
      (2 : Rat) ^ Khovanov.writhe w * weightedSum model model.identity w := by
  simp only [bracketStates_smoothingStates, List.map_map, weightedSum, Function.comp_def, model.componentCount_eq]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero]
  | cons state states ih =>
    obtain ⟨rs, s⟩ := state
    have hc := componentCount_positive (smoothingRows rs)
    rw [model.componentCount_eq] at hc
    have succ : model.count model.identity rs - 1 + 1 = model.count model.identity rs := by omega
    simp only [List.map_cons, List.sum_cons]
    rw [Rat.mul_add, Rat.mul_add, ih, Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
    have power : loop ^ model.count model.identity rs =
        loop ^ (model.count model.identity rs - 1) * loop := by rw [← Rat.pow_succ, succ]
    unfold stateValue
    rw [power]
    grind

private def twist (w : BraidWord n) : Rat :=
  (Khovanov.paritySign (Khovanov.writhe w) : Rat) * (2 : Rat)^(-2 * Khovanov.writhe w)

private theorem evaluate_weightedSum (model : Model n M) (w : BraidWord n) :
    loop * evaluate 2 (referencePolynomial ⟨n, w⟩) =
      twist w * weightedSum model model.identity w := by
  rw [TwoPassTrace.evaluate_reference 2 (by decide),
    show TwoPassTrace.loopValue 2 = loop by decide +kernel]
  unfold twist TwoPassTrace.normalize
  rw [show -2 * Khovanov.writhe w = -3 * Khovanov.writhe w + Khovanov.writhe w by omega,
    Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have scale := scale_bracketStates model w
  grind

private def denominator (w : BraidWord n) : Int :=
  (w.map fun c => match c.sign with | .positive => -64 | .negative => -4).prod

private theorem twist_cons (c : Crossing n) (w : BraidWord n) :
    twist (c :: w) = (match c.sign with | .positive => (-1/4 : Rat) | .negative => -4) * twist w := by
  have h : Khovanov.writhe (c :: w) = c.sign.exponent + Khovanov.writhe w := rfl
  unfold twist Khovanov.paritySign
  rw [h,Int.mul_add,Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have scale : (2 : Rat)^(-2*c.sign.exponent) =
      (match c.sign with | .positive => (1/4 : Rat) | .negative => 4) := by
    cases c.sign <;> decide +kernel
  have opposite : (c.sign.exponent + Khovanov.writhe w) % 2 = 0 ↔
      Khovanov.writhe w % 2 ≠ 0 := by
    cases c.sign <;> simp [Sign.exponent] <;> omega
  rw [scale]
  simp only [opposite]
  by_cases hw : Khovanov.writhe w % 2 = 0 <;> cases c.sign <;> simp [hw] <;> grind

private theorem denominator_correct (w : BraidWord n) :
    (denominator w : Rat) * twist w = (16 : Rat)^w.length := by
  induction w with
  | nil => simp [denominator, twist, Khovanov.writhe, Khovanov.paritySign, Rat.zpow_zero]
  | cons c w ih =>
    rw [twist_cons,List.length_cons,Rat.pow_succ]
    cases hs : c.sign
    · have step : denominator (c :: w) = -64 * denominator w := by simp [denominator,hs]
      rw [step,Rat.intCast_mul]
      grind
    · have step : denominator (c :: w) = -4 * denominator w := by simp [denominator,hs]
      rw [step,Rat.intCast_mul]
      grind

private def scaledCup (s : Sign) (loops : Nat) : Int :=
  match s with
  | .positive => if loops = 0 then 4 else -17
  | .negative => if loops = 0 then 64 else -272

private theorem scaledCup_cast (s : Sign) (loops : Nat) (bound : loops ≤ 1) :
    (scaledCup s loops : Rat) = 16 * cupWeight s * loop ^ loops := by
  have small : loops = 0 ∨ loops = 1 := by omega
  rcases small with rfl | rfl <;> cases s <;> decide +kernel

private def scaledClose (n circles : Nat) : Int := (-17)^circles * (4 : Int)^(n+1-circles)

private theorem scaledClose_cast (n circles : Nat) (bound : circles ≤ n+1) :
    (scaledClose n circles : Rat) = (4 : Rat)^(n+1) * loop ^ circles := by
  have split : n+1 = n+1-circles+circles := by omega
  have cancel : (4 : Rat) * loop = -17 := by decide +kernel
  simp only [scaledClose, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_neg, Rat.intCast_ofNat]
  calc
    _ = (4 : Rat)^(n+1-circles) * (4 * loop)^circles := by rw [cancel, Rat.mul_comm]
    _ = (4 : Rat)^(n+1) * loop^circles := by
      rw [Lean.Grind.CommSemiring.mul_pow, ← Rat.mul_assoc, ← Lean.Grind.Semiring.pow_add, ← split]

private def vectorStep (model : Model n (Fin size)) (c : Crossing n) (tail : Array Int) :
    Array Int :=
  Array.ofFn fun m =>
    let (loops, target) := model.appendSmoothing m (c.index, true)
    16 * tail[m.val]! + scaledCup c.sign loops * tail[target.val]!

private def traceVector (model : Model n (Fin size)) (w : BraidWord n) : Array Int :=
  w.foldr (vectorStep model) (Array.ofFn fun m => scaledClose n (model.closes m))

private theorem lookup_ofFn (f : Fin size → Int) (m : Fin size) :
    (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem traceVector_cast (model : Model n (Fin size))
    (vertical : ∀ m i, model.appendSmoothing m (i, false) = (0, m))
    (closeBound : ∀ m, model.closes m ≤ n + 1)
    (loopBound : ∀ m i, (model.appendSmoothing m (i, true)).1 ≤ 1)
    (w : BraidWord n) (m : Fin size) :
    ((traceVector model w)[m.val]! : Rat) =
      (4 : Rat)^(n+1) * (16 : Rat)^w.length * weightedSum model m w := by
  induction w generalizing m with
  | nil =>
    rw [traceVector, List.foldr_nil, lookup_ofFn, scaledClose_cast _ _ (closeBound m)]
    simp [weightedSum, smoothingStates, stateValue, Model.count, Rat.one_mul, Rat.mul_one, Rat.add_zero]
  | cons c w ih =>
    simp only [traceVector, List.foldr_cons, vectorStep, lookup_ofFn]
    change ((16 * (traceVector model w)[m.val]! + scaledCup c.sign
      (model.appendSmoothing m (c.index, true)).1 *
        (traceVector model w)[(model.appendSmoothing m (c.index, true)).2.val]! : Int) : Rat) = _
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, ih,
      scaledCup_cast _ _ (loopBound m c.index), weightedSum_cons model vertical, List.length_cons,
      Rat.pow_succ]
    grind

/-- An integer test for unit Jones evaluation at bracket parameter two. -/
def unitAtTwo (model : Model n (Fin size)) (w : BraidWord n) : Bool :=
  (traceVector model w)[model.identity.val]! == -17 * (4 : Int)^n * denominator w

/-- The integer test is equivalent to unit evaluation of the reference Jones
polynomial at bracket parameter two. -/
theorem unitAtTwo_iff_evaluate (model : Model n (Fin size))
    (vertical : ∀ m i, model.appendSmoothing m (i, false) = (0, m))
    (closeBound : ∀ m, model.closes m ≤ n+1)
    (loopBound : ∀ m i, (model.appendSmoothing m (i, true)).1 ≤ 1)
    (w : BraidWord n) :
    unitAtTwo model w = true ↔ evaluate 2 (referencePolynomial ⟨n,w⟩) = 1 := by
  have power_ne (x : Rat) (h : x ≠ 0) (k : Nat) : x^k ≠ 0 := by
    induction k with
    | zero => simp [Rat.pow_zero]
    | succ k ih =>
      rw [Rat.pow_succ]
      grind
  let factor := (4 : Rat)^(n+1) * (denominator w : Rat) * loop
  have factor_ne : factor ≠ 0 := by
    have sound := denominator_correct w
    have p16 : (16 : Rat)^w.length ≠ 0 := power_ne _ (by decide) _
    have p4 : (4 : Rat)^(n+1) ≠ 0 := power_ne _ (by decide) _
    have nonzero : loop ≠ 0 := by decide +kernel
    dsimp only [factor]
    grind
  have lhs : ((traceVector model w)[model.identity.val]! : Rat) =
      factor * evaluate 2 (referencePolynomial ⟨n,w⟩) := by
    rw [traceVector_cast model vertical closeBound loopBound]
    have eval := evaluate_weightedSum model w
    have denom := denominator_correct w
    unfold factor
    grind
  have rhs : ((-17 * (4 : Int)^n * denominator w : Int) : Rat) = factor := by
    have clearLoop : (4 : Rat) * loop = -17 := by decide +kernel
    simp only [factor, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_neg, Rat.intCast_ofNat, Rat.pow_succ]
    grind
  change ((traceVector model w)[model.identity.val]! == _) = true ↔ _
  rw [beq_iff_eq, ← Rat.intCast_inj, lhs, rhs]
  constructor
  · intro equality
    grind
  · intro equality
    simp [equality, Rat.mul_one]

/-- Every braid with unit Jones polynomial passes the matching test. -/
theorem unitAtTwo_of_unit (model : Model n (Fin size))
    (vertical : ∀ m i, model.appendSmoothing m (i, false) = (0, m))
    (closeBound : ∀ m, model.closes m ≤ n+1)
    (loopBound : ∀ m i, (model.appendSmoothing m (i, true)).1 ≤ 1)
    (w : BraidWord n) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    unitAtTwo model w = true := by
  apply (unitAtTwo_iff_evaluate model vertical closeBound loopBound w).mpr
  have value : evaluate 2 (referencePolynomial ⟨n, w⟩) = evaluate 2 [(0, 1)] := by
    apply evaluate_congr
    intro e
    rw [referencePolynomial_correct, unit]
    simp [coefficient, oneCoefficient]
  rw [value]
  decide +kernel

private def signings : List (Fin n) → List (BraidWord n)
  | [] => [[]]
  | i :: is => (signings is).flatMap fun w => [⟨i,.positive⟩ :: w, ⟨i,.negative⟩ :: w]

private theorem mem_signings (w : BraidWord n) : w ∈ signings (w.map Crossing.index) := by
  induction w with
  | nil => simp [signings]
  | cons c w ih =>
    obtain ⟨i,s⟩ := c
    exact List.mem_flatMap.mpr ⟨w,ih,by cases s <;> simp⟩

private def mix (i : Fin n) (loops : Nat) :
    List (BraidWord n × Int) → List (BraidWord n × Int) → List (BraidWord n × Int)
  | (word,v) :: vs, (_,c) :: cs =>
    (⟨i,.positive⟩ :: word,16*v + scaledCup .positive loops*c) ::
      (⟨i,.negative⟩ :: word,16*v + scaledCup .negative loops*c) :: mix i loops vs cs
  | _, _ => []

private def traceBatchFrom (model : Model n (Fin size)) (suffix : BraidWord n)
    (initial : Fin size → Int) (m : Fin size) : List (Fin n) → List (BraidWord n × Int)
  | [] => [(suffix,initial m)]
  | i :: is =>
    let (loops,target) := model.appendSmoothing m (i,true)
    mix i loops (traceBatchFrom model suffix initial m is)
      (traceBatchFrom model suffix initial target is)

private def traceBatch (model : Model n (Fin size)) (m : Fin size) (order : List (Fin n)) :
    List (BraidWord n × Int) :=
  traceBatchFrom model [] (fun state => scaledClose n (model.closes state)) m order

private def traceValue (model : Model n (Fin size)) (m : Fin size) (w : BraidWord n) : Int :=
  (traceVector model w)[m.val]!

private theorem traceValue_cons (model : Model n (Fin size)) (m : Fin size)
    (c : Crossing n) (w : BraidWord n) :
    traceValue model m (c :: w) =
      let (loops,target) := model.appendSmoothing m (c.index,true)
      16 * traceValue model m w + scaledCup c.sign loops * traceValue model target w := by
  simp only [traceValue, traceVector, List.foldr_cons, vectorStep, lookup_ofFn]

private theorem mix_map (model : Model n (Fin size)) (m : Fin size) (i : Fin n)
    (words : List (BraidWord n)) :
    let (loops,target) := model.appendSmoothing m (i,true)
    mix i loops (words.map fun w => (w,traceValue model m w))
      (words.map fun w => (w,traceValue model target w)) =
        (words.flatMap fun w => [⟨i,.positive⟩ :: w, ⟨i,.negative⟩ :: w]).map
          (fun w => (w,traceValue model m w)) := by
  induction words with
  | nil => rfl
  | cons w words ih =>
    simp only [List.map_cons, mix, List.flatMap_cons, List.cons_append, List.nil_append,
      traceValue_cons, ih]

private theorem traceBatch_eq (model : Model n (Fin size)) (m : Fin size) (is : List (Fin n)) :
    traceBatch model m is = (signings is).map fun w => (w,traceValue model m w) := by
  induction is generalizing m with
  | nil => simp only [traceBatch, traceBatchFrom, signings, List.map_cons, List.map_nil, traceValue, traceVector,
      List.foldr_nil, lookup_ofFn]
  | cons i is ih =>
    unfold traceBatch at ih ⊢
    simp only [traceBatchFrom, signings, ih]
    exact mix_map model m i (signings is)

/-- Evaluate all signings of one unsigned order by reusing the smoothing
subtotals. The two sign choices are combined in one traversal of each pair
of subtotal lists. -/
def unitSigningsAtTwo (model : Model n (Fin size)) (is : List (Fin n)) : List (BraidWord n) :=
  ((traceBatch model model.identity is).filterMap fun (w,value) =>
    Option.guard (fun _ => value == -17 * (4 : Int)^n * denominator w) w)

theorem unitSigningsAtTwo_eq_filter (model : Model n (Fin size)) (is : List (Fin n)) :
    unitSigningsAtTwo model is = (signings is).filter (unitAtTwo model) := by
  rw [unitSigningsAtTwo, traceBatch_eq, List.filterMap_map]
  rw [← List.filterMap_eq_filter]
  congr 1

theorem mem_unitSigningsAtTwo (model : Model n (Fin size)) (w : BraidWord n)
    (pass : unitAtTwo model w = true) :
    w ∈ unitSigningsAtTwo model (w.map Crossing.index) := by
  rw [unitSigningsAtTwo_eq_filter]
  exact List.mem_filter.mpr ⟨mem_signings w, pass⟩

private theorem traceBatchFrom_suffix_eq (model : Model n (Fin size))
    (m : Fin size) (is : List (Fin n)) (suffix : BraidWord n) :
    traceBatchFrom model suffix (fun state => traceValue model state suffix) m is =
      ((signings is).map (· ++ suffix)).map (fun w => (w,traceValue model m w)) := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [traceBatchFrom, ih]
    have mixed := mix_map model m i ((signings is).map (· ++ suffix))
    dsimp only at mixed
    rw [mixed, signings, List.flatMap_map]
    simp only [List.map_flatMap]
    rfl

private def scalarTrace (model : Model n (Fin size)) (m : Fin size) : BraidWord n → Int
  | [] => scaledClose n (model.closes m)
  | c :: w =>
    let (loops,target) := model.appendSmoothing m (c.index,true)
    if target = m then (16 + scaledCup c.sign loops) * scalarTrace model m w
    else 16 * scalarTrace model m w + scaledCup c.sign loops * scalarTrace model target w

private theorem scalarTrace_eq (model : Model n (Fin size)) (m : Fin size) (w : BraidWord n) :
    scalarTrace model m w = traceValue model m w := by
  induction w generalizing m with
  | nil => simp only [scalarTrace,traceValue,traceVector,List.foldr_nil,lookup_ofFn]
  | cons c w ih =>
    simp only [scalarTrace,traceValue_cons,ih]
    split
    · rename_i same
      rw [same,Int.add_mul]
    · rfl

/-- Evaluate the signings of an unsigned prefix with one fixed signed suffix.
The fixed suffix contributes its scalar transfer at each boundary state. -/
def unitSigningsAtTwoEndingWith (model : Model n (Fin size)) (indices : List (Fin n))
    (suffix : BraidWord n) : List (BraidWord n) :=
  (traceBatchFrom model suffix (fun state => scalarTrace model state suffix) model.identity indices).filterMap
    fun (w,value) => Option.guard (fun _ => value == -17 * (4 : Int)^n * denominator w) w

theorem unitSigningsAtTwoEndingWith_eq_filter (model : Model n (Fin size)) (indices : List (Fin n))
    (suffix : BraidWord n) :
    unitSigningsAtTwoEndingWith model indices suffix =
      ((signings indices).map (· ++ suffix)).filter (unitAtTwo model) := by
  unfold unitSigningsAtTwoEndingWith
  simp only [scalarTrace_eq, traceBatchFrom_suffix_eq]
  rw [List.filterMap_map, ← List.filterMap_eq_filter]
  rfl

theorem mem_unitSigningsAtTwoEndingWith (model : Model n (Fin size)) (initial suffix : BraidWord n)
    (pass : unitAtTwo model (initial ++ suffix) = true) :
    initial ++ suffix ∈ unitSigningsAtTwoEndingWith model (initial.map Crossing.index) suffix := by
  rw [unitSigningsAtTwoEndingWith_eq_filter]
  exact List.mem_filter.mpr ⟨List.mem_map_of_mem (mem_signings initial),pass⟩

/-- The residue at bracket parameter two after removing one closure loop.
Smoothing paths with another loop contribute zero modulo seventeen. -/
private def singleLoopStep (model : Model n (Fin size)) (c : Crossing n) (tail : Array Int) :
    Array Int :=
  Array.ofFn fun m =>
    let (loops,target) := model.appendSmoothing m (c.index,true)
    16 * tail[m.val]! + if loops = 0 then scaledCup c.sign 0 * tail[target.val]! else 0

private def singleLoopVector (model : Model n (Fin size)) (w : BraidWord n) : Array Int :=
  w.foldr (singleLoopStep model)
    (Array.ofFn fun m => if model.closes m = 1 then (4 : Int)^n else 0)

private theorem scaledClose_mod_two_loops (n circles : Nat) (positive : 0 < circles) :
    scaledClose n circles % 289 = (-17 * (if circles = 1 then (4 : Int)^n else 0)) % 289 := by
  by_cases one : circles = 1
  · subst circles
    simp [scaledClose]
  · have power : (-17 : Int)^circles = (-17 : Int)^(circles-2) * 289 := by
      calc
        (-17 : Int)^circles = (-17 : Int)^((circles-2)+2) := by
          congr 1
          omega
        _ = _ := by rw [Lean.Grind.Semiring.pow_add]; rfl
    simp only [one,ite_false,Int.mul_zero,Int.zero_emod,scaledClose,power]
    rw [Int.mul_right_comm,Int.mul_emod_left]

private theorem mod_step (loopCount : Nat) (bound : loopCount ≤ 1) (s : Sign)
    (x y a b : Int) (hx : x % 289 = (-17*a) % 289) (hy : y % 289 = (-17*b) % 289) :
    (16*x + scaledCup s loopCount*y) % 289 =
      (-17*(16*a + if loopCount = 0 then scaledCup s 0*b else 0)) % 289 := by
  calc
    (16*x + scaledCup s loopCount*y) % 289 =
        (16*(-17*a) + scaledCup s loopCount*(-17*b)) % 289 := by
      rw [Int.add_emod,Int.mul_emod 16 x,Int.mul_emod (scaledCup s loopCount) y,hx,hy]
      rw [← Int.mul_emod,← Int.mul_emod,← Int.add_emod]
    _ = _ := by
      have casesLoop : loopCount = 0 ∨ loopCount = 1 := by omega
      rcases casesLoop with rfl | rfl <;> cases s <;> simp [scaledCup] <;> omega

private theorem traceVector_mod_two_loops (model : Model n (Fin size))
    (positive : ∀ m, 0 < model.closes m)
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (w : BraidWord n) (m : Fin size) :
    (traceVector model w)[m.val]! % 289 =
      (-17 * (singleLoopVector model w)[m.val]!) % 289 := by
  induction w generalizing m with
  | nil =>
    simp only [traceVector,singleLoopVector,List.foldr_nil,lookup_ofFn]
    exact scaledClose_mod_two_loops n _ (positive m)
  | cons c w ih =>
    simp only [traceVector,singleLoopVector,List.foldr_cons,vectorStep,singleLoopStep,lookup_ofFn]
    exact mod_step _ (loopsBound m c.index) c.sign _ _ _ _ (ih m)
      (ih (model.appendSmoothing m (c.index,true)).2)

/-- The integer contribution of paths with one final loop and no earlier loops. -/
def singleLoopEntry (model : Model n (Fin size)) (w : BraidWord n) (m : Fin size) : Int :=
  (singleLoopVector model w)[m.val]!

def singleLoopWeight (s : Sign) : Int := scaledCup s 0

@[simp] theorem singleLoopEntry_nil (model : Model n (Fin size)) (m : Fin size) :
    singleLoopEntry model [] m = if model.closes m = 1 then (4 : Int)^n else 0 := by
  simp only [singleLoopEntry,singleLoopVector,List.foldr_nil,lookup_ofFn]

theorem singleLoopEntry_cons (model : Model n (Fin size)) (c : Crossing n)
    (w : BraidWord n) (m : Fin size) :
    singleLoopEntry model (c :: w) m =
      16 * singleLoopEntry model w m +
        if (model.appendSmoothing m (c.index,true)).1 = 0 then
          singleLoopWeight c.sign * singleLoopEntry model w (model.appendSmoothing m (c.index,true)).2
        else 0 := by
  simp only [singleLoopEntry,singleLoopVector,List.foldr_cons,singleLoopStep,
    lookup_ofFn,singleLoopWeight]

/-- Compare the single-loop contribution to the normalization modulo seventeen. -/
def checkSingleLoop (w : BraidWord n) (value : Int) : Bool :=
  value % 17 == ((4 : Int)^n * denominator w) % 17

/-- A necessary Jones test at bracket parameter two that only keeps smoothing
paths with one loop in total. -/
def unitAtTwoMod17 (model : Model n (Fin size)) (w : BraidWord n) : Bool :=
  checkSingleLoop w (singleLoopEntry model w model.identity)

theorem unitAtTwoMod17_of_unitAtTwo (model : Model n (Fin size))
    (positive : ∀ m, 0 < model.closes m)
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (w : BraidWord n) (unit : unitAtTwo model w = true) : unitAtTwoMod17 model w = true := by
  have equation : (traceVector model w)[model.identity.val]! =
      -17 * ((4 : Int)^n * denominator w) := by
    have := beq_iff_eq.mp (show ((traceVector model w)[model.identity.val]! ==
      -17 * (4 : Int)^n * denominator w) = true from unit)
    rwa [Int.mul_assoc] at this
  have congruence := traceVector_mod_two_loops model positive loopsBound w model.identity
  rw [equation] at congruence
  apply beq_iff_eq.mpr
  unfold singleLoopEntry
  omega

private def encodeResidue (x : Int) : UInt32 := UInt32.ofNat (x % 65521).toNat

private theorem residue_bound (x : Int) : (x % 65521).toNat < 65521 := by
  have bound := Int.emod_lt_of_pos x (show (0 : Int) < 65521 by decide)
  omega

private theorem encodeResidue_toNat (x : Int) : (encodeResidue x).toNat = (x % 65521).toNat := by
  unfold encodeResidue
  apply UInt32.toNat_ofNat_of_lt'
  change (x % 65521).toNat < 2^32
  exact Nat.lt_trans (residue_bound x) (by decide)

private theorem encodeResidue_linear (x y weight : Int) :
    (16 * encodeResidue x + encodeResidue weight * encodeResidue y) % 65521 =
      encodeResidue (16*x + weight*y) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_mul]
  simp only [encodeResidue_toNat]
  change ((16 * (x % 65521).toNat % 2^32 +
    (weight % 65521).toNat * (y % 65521).toNat % 2^32) % 2^32) % 65521 =
      ((16*x + weight*y) % 65521).toNat
  have xBound := residue_bound x
  have yBound := residue_bound y
  have weightBound := residue_bound weight
  have a : 16 * (x % 65521).toNat ≤ 16 * 65520 :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt_succ xBound)
  have b : (weight % 65521).toNat * (y % 65521).toNat ≤ 65520 * 65520 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ weightBound) (Nat.le_of_lt_succ yBound)
  rw [Nat.mod_eq_of_lt (by omega : 16 * (x % 65521).toNat < 2^32),
    Nat.mod_eq_of_lt (by omega : (weight % 65521).toNat * (y % 65521).toNat < 2^32),
    Nat.mod_eq_of_lt (by omega : 16 * (x % 65521).toNat +
      (weight % 65521).toNat * (y % 65521).toNat < 2^32)]
  have nonneg (z : Int) : 0 ≤ z % 65521 := Int.emod_nonneg _ (by decide)
  have congruent : (16 * (x % 65521) + (weight % 65521) * (y % 65521)) % 65521 =
      (16*x + weight*y) % 65521 := by
    rw [Int.add_emod, Int.mul_emod 16, Int.emod_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
  have sumNonneg : 0 ≤ 16 * (x % 65521) + (weight % 65521) * (y % 65521) := by
    exact Int.add_nonneg (Int.mul_nonneg (by decide) (nonneg x)) (Int.mul_nonneg (nonneg weight) (nonneg y))
  have p := congrArg Int.toNat congruent
  rwa [Int.toNat_emod sumNonneg (by decide), Int.toNat_add
    (Int.mul_nonneg (by decide) (nonneg x)) (Int.mul_nonneg (nonneg weight) (nonneg y)),
    Int.toNat_mul (by decide : (0 : Int) ≤ 16) (nonneg x),
    Int.toNat_mul (nonneg weight) (nonneg y)] at p

private def vectorStepResidue (model : Model n (Fin size)) (c : Crossing n)
    (tail : Array UInt32) : Array UInt32 :=
  Array.ofFn fun m =>
    let (loops, target) := model.appendSmoothing m (c.index, true)
    (16 * tail[m.val]! + encodeResidue (scaledCup c.sign loops) * tail[target.val]!) % 65521

private def traceVectorResidue (model : Model n (Fin size)) (w : BraidWord n) : Array UInt32 :=
  w.foldr (vectorStepResidue model)
    (Array.ofFn fun m => encodeResidue (scaledClose n (model.closes m)))

private theorem traceVectorResidue_correct (model : Model n (Fin size))
    (w : BraidWord n) (m : Fin size) :
    (traceVectorResidue model w)[m.val]! = encodeResidue (traceVector model w)[m.val]! := by
  induction w generalizing m with
  | nil => simp [traceVectorResidue, traceVector]
  | cons c w ih =>
    let p := model.appendSmoothing m (c.index, true)
    have arrayLookup (f : Fin size → UInt32) :
        (Array.ofFn f)[m.val]! = f m := by
      rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
    simp only [traceVectorResidue, traceVector, List.foldr_cons,
      vectorStepResidue, vectorStep, arrayLookup, lookup_ofFn]
    change (16 * (traceVectorResidue model w)[m.val]! +
      encodeResidue (scaledCup c.sign p.1) * (traceVectorResidue model w)[p.2.val]!) % 65521 =
      encodeResidue (16 * (traceVector model w)[m.val]! +
        scaledCup c.sign p.1 * (traceVector model w)[p.2.val]!)
    rw [ih m, ih p.2, encodeResidue_linear]

/-- A necessary Jones test at bracket parameter two, using bounded residues. -/
def unitAtTwoMod65521 (model : Model n (Fin size)) (w : BraidWord n) : Bool :=
  (traceVectorResidue model w)[model.identity.val]! ==
    encodeResidue (-17 * (4 : Int)^n * denominator w)

theorem unitAtTwoMod65521_of_unitAtTwo (model : Model n (Fin size)) (w : BraidWord n)
    (pass : unitAtTwo model w = true) : unitAtTwoMod65521 model w = true := by
  unfold unitAtTwoMod65521
  rw [traceVectorResidue_correct]
  exact beq_iff_eq.mpr (congrArg encodeResidue (beq_iff_eq.mp pass))


open PackedMatchingArithmetic in
private def batchPositive (w : BraidWord n) : Bool :=
  w.head?.any fun c => c.sign == .positive

open PackedMatchingArithmetic in
private def batchTrace (model : Model n (Fin size)) : List (Fin n) → List (BraidWord n) → Array Nat
  | [], words => Array.ofFn fun m : Fin size =>
    lanes words fun _ => residue (scaledClose n (model.closes m))
  | index :: order, words =>
    let tail := batchTrace model order (words.map List.tail)
    let positive := lanes words fun w => mask (batchPositive w)
    let negative := lanes words fun w => mask (!batchPositive w)
    let guards := lanes words fun _ => payload
    Array.ofFn fun m : Fin size =>
      let (loops, target) := model.appendSmoothing m (index, true)
      if loops = 0 then nonLoop positive negative tail[m.val]! tail[target.val]!
      else PackedMatchingArithmetic.loop guards positive negative tail[m.val]!

private theorem capLoop_target (m : Fin 42) (i : Fin 4)
    (loops : (Strands5.model.appendSmoothing m (i,true)).1 ≠ 0) :
    (Strands5.model.appendSmoothing m (i,true)).2 = m := by
  let check (m : Fin 42) (i : Fin 4) : Bool :=
    decide ((Strands5.model.appendSmoothing m (i,true)).1 ≠ 0 →
      (Strands5.model.appendSmoothing m (i,true)).2 = m)
  have proof : (List.finRange 42).all (fun n => (List.finRange 4).all (check n)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp proof m (List.mem_finRange m))
    i (List.mem_finRange i)) loops

private theorem batchLookup (f : Fin size → Nat) (m : Fin size) :
    (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_ofFn]

open PackedMatchingArithmetic in
private theorem batchTrace_correct (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    (order : List (Fin n)) (words : List (BraidWord n))
    (conforms : ∀ w ∈ words, w.map Crossing.index = order) (m : Fin size) :
    (batchTrace model order words)[m.val]! = lanes words fun w =>
      residue (traceVector model w)[m.val]! := by
  induction order generalizing words m with
  | nil =>
    simp only [batchTrace, batchLookup, lanes]
    congr 1
    apply List.map_congr_left
    intro w member
    have empty : w = [] := List.map_eq_nil_iff.mp (conforms w member)
    subst w
    simp [traceVector]
  | cons index rest ih =>
    have tailConforms : ∀ w ∈ words.map List.tail, w.map Crossing.index = rest := by
      intro v member
      obtain ⟨w, original, rfl⟩ := List.mem_map.mp member
      have form := conforms w original
      cases w with
      | nil => simp at form
      | cons c tail => exact (List.cons.inj (show c.index :: tail.map Crossing.index = index :: rest
          from form)).2
    let smoothing := model.appendSmoothing m (index,true)
    let val (j : Fin size) (w : BraidWord n) : Nat := residue (traceVector model w.tail)[j.val]!
    have foldAt (j : Fin size) :
        (batchTrace model rest (words.map List.tail))[j.val]! = lanes words (val j) := by
      rw [ih _ tailConforms]
      simp only [lanes,List.map_map,Function.comp_def,val]
    have q j : ∀ w ∈ words, val j w < payload := fun w _ => residue_small _
    simp only [batchTrace,batchLookup,foldAt]
    by_cases loopFree : smoothing.1 = 0
    · change (if smoothing.1 = 0 then
        nonLoop (lanes words fun w => mask (batchPositive w))
          (lanes words fun w => mask (!batchPositive w)) (lanes words (val m))
          (lanes words (val smoothing.2))
        else PackedMatchingArithmetic.loop (lanes words fun _ => payload) (lanes words fun w => mask (batchPositive w))
          (lanes words fun w => mask (!batchPositive w)) (lanes words (val m))) = _
      rw [ite_eq_left loopFree, nonLoop_correct _ _ _ _ (q m) (q smoothing.2)]
      unfold lanes
      congr 1
      apply List.map_congr_left
      intro w member
      have form := conforms w member
      cases w with
      | nil => simp at form
      | cons c tail =>
        have indexEq : c.index = index :=
          (List.cons.inj (show c.index :: tail.map Crossing.index = index :: rest from form)).1
        obtain ⟨j,s⟩ := c
        change j = index at indexEq
        subst j
        simp only [batchPositive, List.head?_cons, Option.any_some, val, List.tail_cons,
          traceVector, List.foldr_cons, vectorStep, lookup_ofFn]
        change nonLoopDigit (s == .positive)
          (residue (traceVector model tail)[m.val]!)
          (residue (traceVector model tail)[smoothing.2.val]!) =
            residue (16 * (traceVector model tail)[m.val]! +
              scaledCup s smoothing.1 * (traceVector model tail)[smoothing.2.val]!)
        rw [nonLoopDigit_residue, loopFree]
        cases s <;> rfl
    · change (if smoothing.1 = 0 then
        nonLoop (lanes words fun w => mask (batchPositive w))
          (lanes words fun w => mask (!batchPositive w)) (lanes words (val m))
          (lanes words (val smoothing.2))
        else PackedMatchingArithmetic.loop (lanes words fun _ => payload) (lanes words fun w => mask (batchPositive w))
          (lanes words fun w => mask (!batchPositive w)) (lanes words (val m))) = _
      have endpoint : smoothing.2 = m := loopEndpoint m index loopFree
      have oneLoop : smoothing.1 = 1 := by
        have lim : smoothing.1 ≤ 1 := loopsBound m index
        omega
      rw [ite_eq_right loopFree, loop_correct _ _ _ (q m)]
      unfold lanes
      congr 1
      apply List.map_congr_left
      intro w member
      have form := conforms w member
      cases w with
      | nil => simp at form
      | cons c tail =>
        have indexEq : c.index = index :=
          (List.cons.inj (show c.index :: tail.map Crossing.index = index :: rest from form)).1
        obtain ⟨j,s⟩ := c
        change j = index at indexEq
        subst j
        simp only [batchPositive,List.head?_cons,Option.any_some,val,List.tail_cons,
          traceVector,List.foldr_cons,vectorStep,lookup_ofFn]
        change loopDigit (s == .positive) (residue (traceVector model tail)[m.val]!) =
          residue (16 * (traceVector model tail)[m.val]! +
            scaledCup s smoothing.1 * (traceVector model tail)[smoothing.2.val]!)
        rw [loopDigit_residue, endpoint, oneLoop]
        congr 1
        cases s <;> simp [scaledCup] <;> omega

private def filterPackedUnitAtTwo (words : List (BraidWord n)) (v : Nat) : List (BraidWord n) :=
  (words.zipIdx.filter fun (w,j) => PackedDigits.digit PackedMatchingArithmetic.laneWidth v j ==
    PackedMatchingArithmetic.residue (-17 * (4 : Int)^n * denominator w)).map Prod.fst

/-- Filter signings of one order in a finite matching model by checking their mod-two-power
matching traces in a packed vector. -/
def packedUnitAtTwoForModel (model : Model n (Fin size))
    (order : List (Fin n)) (words : List (BraidWord n)) : List (BraidWord n) :=
  filterPackedUnitAtTwo words (batchTrace model order words)[model.identity.val]!

private def nextBatchStates (model : Model n (Fin size)) (index : Fin n)
    (states : List (Fin size)) : List (Fin size) :=
  (states ++ states.map (fun m => (model.appendSmoothing m (index, true)).2)).eraseDups

open PackedMatchingArithmetic in
private def sparseBatchTrace (model : Model n (Fin size)) :
    List (Fin n) → List (BraidWord n) → List (Fin size) → List (Fin size × Nat)
  | [], words, states => states.map fun m =>
    (m, lanes words fun _ => residue (scaledClose n (model.closes m)))
  | index :: order, words, states =>
    let tail := sparseBatchTrace model order (words.map List.tail) (nextBatchStates model index states)
    let positive := lanes words fun w => mask (batchPositive w)
    let negative := lanes words fun w => mask (!batchPositive w)
    let guards := lanes words fun _ => payload
    states.map fun m =>
      let (loops, target) := model.appendSmoothing m (index, true)
      let vertical := (tail.lookup m).getD 0
      (m, if loops = 0 then nonLoop positive negative vertical ((tail.lookup target).getD 0)
          else PackedMatchingArithmetic.loop guards positive negative vertical)

private theorem sparseBatchLookup (f : Fin size → Nat) (states : List (Fin size))
    (m : Fin size) (member : m ∈ states) :
    ((states.map fun j => (j, f j)).lookup m).getD 0 = f m := by
  induction states with
  | nil => simp at member
  | cons j states ih =>
    by_cases same : m = j
    · subst j
      simp
    · have off : (m == j) = false := Bool.eq_false_iff.mpr (fun equal => same (beq_iff_eq.mp equal))
      simpa only [List.map_cons, List.lookup, off] using
        ih ((List.mem_cons.mp member).resolve_left same)

private theorem sparseBatchTrace_eq (model : Model n (Fin size)) (order : List (Fin n))
    (words : List (BraidWord n)) (states : List (Fin size)) (m : Fin size)
    (member : m ∈ states) :
    ((sparseBatchTrace model order words states).lookup m).getD 0 =
      (batchTrace model order words)[m.val]! := by
  induction order generalizing words states m with
  | nil => simp only [sparseBatchTrace, sparseBatchLookup _ _ _ member, batchTrace, batchLookup]
  | cons index order ih =>
    have vertical : m ∈ nextBatchStates model index states := by
      exact List.mem_eraseDups.mpr (List.mem_append_left _ member)
    have horizontal : (model.appendSmoothing m (index, true)).2 ∈
        nextBatchStates model index states := by
      exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_map_of_mem member))
    simp only [sparseBatchTrace, sparseBatchLookup _ _ _ member, batchTrace, batchLookup,
      ih _ _ _ vertical, ih _ _ _ horizontal]

/-- Check the packed trace using the matching states reachable from the identity. -/
def packedUnitAtTwoForModelSparse (model : Model n (Fin size))
    (order : List (Fin n)) (words : List (BraidWord n)) : List (BraidWord n) :=
  let v := ((sparseBatchTrace model order words [model.identity]).lookup model.identity).getD 0
  filterPackedUnitAtTwo words v

theorem packedUnitAtTwoForModelSparse_eq (model : Model n (Fin size))
    (order : List (Fin n)) (words : List (BraidWord n)) :
    packedUnitAtTwoForModelSparse model order words = packedUnitAtTwoForModel model order words := by
  simp only [packedUnitAtTwoForModelSparse, packedUnitAtTwoForModel,
    sparseBatchTrace_eq model order words [model.identity] model.identity (by simp)]

/-- A signing survives the sparse packed check exactly when its scalar residues agree. -/
theorem mem_packedUnitAtTwoForModelSparse_iff (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    {order : List (Fin n)} {words : List (BraidWord n)}
    (conforms : ∀ w ∈ words, w.map Crossing.index = order) (w : BraidWord n) :
    w ∈ packedUnitAtTwoForModelSparse model order words ↔ w ∈ words ∧
      PackedMatchingArithmetic.residue (traceVector model w)[model.identity.val]! =
        PackedMatchingArithmetic.residue (-17 * (4 : Int)^n * denominator w) := by
  rw [packedUnitAtTwoForModelSparse_eq]
  have digit (idx : Nat) (row : words[idx]? = some w) :
      PackedDigits.digit PackedMatchingArithmetic.laneWidth
        ((batchTrace model order words)[model.identity.val]!) idx =
        PackedMatchingArithmetic.residue (traceVector model w)[model.identity.val]! := by
    simp only [batchTrace_correct model loopsBound loopEndpoint order words conforms,
      PackedMatchingArithmetic.lanes]
    rw [PackedDigits.digit_pack _ _ (fun x mem => by
      obtain ⟨word,_,rfl⟩ := List.mem_map.mp mem
      exact Nat.lt_trans (PackedMatchingArithmetic.residue_small _) (by decide +kernel))]
    rw [List.getElem?_map,row]
    rfl
  change w ∈ filterPackedUnitAtTwo words (batchTrace model order words)[model.identity.val]! ↔ _
  unfold filterPackedUnitAtTwo
  constructor
  · intro member
    obtain ⟨⟨word,idx⟩,listed,rfl⟩ := List.mem_map.mp member
    obtain ⟨paired,accepted⟩ := List.mem_filter.mp listed
    have row := List.mk_mem_zipIdx_iff_getElem?.mp paired
    exact ⟨List.mem_iff_getElem?.mpr ⟨idx,row⟩, (digit idx row).symm.trans (beq_iff_eq.mp accepted)⟩
  · rintro ⟨member,accepted⟩
    obtain ⟨idx,row⟩ := List.mem_iff_getElem?.mp member
    exact List.mem_map.mpr ⟨(w,idx),List.mem_filter.mpr ⟨
      List.mk_mem_zipIdx_iff_getElem?.mpr row, beq_iff_eq.mpr ((digit idx row).trans accepted)⟩,rfl⟩

open PackedMatchingArithmetic in
/-- Check that every signing in a batch fails the packed Jones trace. This uses
one guard-bit comparison for the entire batch. -/
def packedRejectsAllAtTwo (model : Model n (Fin size))
    (order : List (Fin n)) (words : List (BraidWord n)) : Bool :=
  let actual := ((sparseBatchTrace model order words [model.identity]).lookup model.identity).getD 0
  let expected := lanes words fun w => residue (-17 * (4 : Int)^n * denominator w)
  allDifferent words actual expected

/-- A row of an exposed transfer uses positions in the next layer of the tape. -/
structure PackedTapeRow where
  vertical : Nat
  horizontal : Nat
  closesLoop : Bool

/-- The order fixes all transition addresses and terminal closure values. -/
inductive PackedTape where
  | terminal (values : List Nat)
  | crossing (rows : List PackedTapeRow) (next : PackedTape)

open PackedMatchingArithmetic in
private def evaluatePackedRows (rows : List PackedTapeRow) (words : List (BraidWord n))
    (tail : Array Nat) : Array Nat :=
  let positive := lanes words fun w => mask (batchPositive w)
  let negative := lanes words fun w => mask (!batchPositive w)
  let guards := lanes words fun _ => payload
  (rows.map fun row =>
    let vertical := tail[row.vertical]!
    if row.closesLoop then PackedMatchingArithmetic.loop guards positive negative vertical
    else nonLoop positive negative vertical tail[row.horizontal]!).toArray

open PackedMatchingArithmetic in
def PackedTape.evaluate : PackedTape → List (BraidWord n) → Array Nat
  | .terminal values, words => (values.map fun value => lanes words fun _ => value).toArray
  | .crossing rows next, words => evaluatePackedRows rows words (next.evaluate (words.map List.tail))

open PackedMatchingArithmetic in
/-- Check the packed trace using the transition addresses in a compiled order. -/
def packedTapeRejectsAllAtTwo (n : Nat) (tape : PackedTape) (words : List (BraidWord n)) : Bool :=
  let actual := (tape.evaluate words)[0]!
  let expected := lanes words fun w => residue (-17 * (4 : Int)^n * denominator w)
  allDifferent words actual expected

/-- Decode compact rows with one flag bit and two fixed-width addresses. -/
def PackedTape.ofCodes (addressBits : Nat) (terminal : List Nat) : List (List Nat) → PackedTape
  | [] => .terminal terminal
  | digits :: layers =>
    let base := 2 ^ addressBits
    .crossing (digits.map fun digit => ⟨digit / (2 * base), digit / 2 % base, digit % 2 == 1⟩)
      (ofCodes addressBits terminal layers)

private def checkTapeRow (model : Model n (Fin size)) (index : Fin n) (next : Array (Fin size))
    (state : Fin size) (row : PackedTapeRow) : Bool :=
  let (loops, target) := model.appendSmoothing state (index, true)
  next[row.vertical]? == some state && next[row.horizontal]? == some target &&
    row.closesLoop == (loops != 0)

open PackedMatchingArithmetic in
/-- Check each address against the model and each terminal entry against its closure value. -/
def PackedTape.check (model : Model n (Fin size)) :
    List (Fin n) → List (List (Fin size)) → PackedTape → Bool
  | [], [states], .terminal values => values == states.map (fun m => residue (scaledClose n (model.closes m)))
  | index :: order, states :: next :: layers, .crossing rows tape =>
    (rows.length == states.length && (states.zip rows).all
      (fun (m, r) => checkTapeRow model index next.toArray m r)) &&
      tape.check model order (next :: layers)
  | _, _, _ => false

private theorem tapeLookupMap {l : List α} {i : Nat} {a : α} (atIndex : l[i]? = some a)
    [Inhabited β] (f : α → β) : (l.map f).toArray[i]! = f a := by
  obtain ⟨within, same⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [getElem!_pos _ _ (by simpa using within)]
  simp [same]

open PackedMatchingArithmetic in
private theorem checkedTapeValue (model : Model n (Fin size)) (order : List (Fin n))
    (states : List (Fin size)) (layers : List (List (Fin size))) (tape : PackedTape)
    (checked : tape.check model order (states :: layers) = true)
    (words : List (BraidWord n)) (idx : Nat) (m : Fin size) (listed : states[idx]? = some m) :
    (tape.evaluate words)[idx]! = (batchTrace model order words)[m.val]! := by
  induction order generalizing states layers tape words idx m with
  | nil =>
    cases layers with
    | cons => contradiction
    | nil =>
      cases tape with
      | crossing => contradiction
      | terminal values =>
        obtain rfl := beq_iff_eq.mp (show
          (values == states.map fun m => residue (scaledClose n (model.closes m))) = true from checked)
        simp only [PackedTape.evaluate, List.map_map, Function.comp_apply, tapeLookupMap listed,
          batchTrace, batchLookup]
  | cons index order ih =>
    cases layers with
    | nil => contradiction
    | cons next layers =>
      cases tape with
      | terminal => contradiction
      | crossing rows tape =>
        have checked : ((rows.length == states.length && (states.zip rows).all
            (fun (m, r) => checkTapeRow model index next.toArray m r)) &&
            tape.check model order (next :: layers)) = true := checked
        obtain ⟨localCheck, deeper⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨sizeEq, addresses⟩ := Bool.and_eq_true_iff.mp localCheck
        obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp listed
        have inside : idx < rows.length := by simpa only [beq_iff_eq.mp sizeEq] using valid
        let row := rows[idx]'inside
        have rowAt : rows[idx]? = some row := List.getElem?_eq_getElem inside
        have zipped : (m,row) ∈ states.zip rows := by
          apply List.mem_of_getElem? (i := idx)
          rw [List.getElem?_zip_eq_some]
          exact ⟨listed,rowAt⟩
        let cap := model.appendSmoothing m (index, true)
        have rule := List.all_eq_true.mp addresses _ zipped
        have rule : (next.toArray[row.vertical]? == some m &&
            next.toArray[row.horizontal]? == some cap.2 && row.closesLoop == (cap.1 != 0)) = true := rule
        obtain ⟨both, loop⟩ := Bool.and_eq_true_iff.mp rule
        obtain ⟨vertical, horizontal⟩ := Bool.and_eq_true_iff.mp both
        have v := ih next layers tape deeper (words.map List.tail) row.vertical m
          (by simpa only [List.getElem?_toArray] using beq_iff_eq.mp vertical)
        have h := ih next layers tape deeper (words.map List.tail) row.horizontal cap.2
          (by simpa only [List.getElem?_toArray] using beq_iff_eq.mp horizontal)
        simp only [PackedTape.evaluate, evaluatePackedRows, tapeLookupMap rowAt,
          v, h, batchTrace, batchLookup, beq_iff_eq.mp loop]
        by_cases loopFree : cap.1 = 0 <;> simp [cap, loopFree] at *

/-- A checked tape can replace a sparse matching trace for the residue rejection test. -/
theorem packedRejectsAllAtTwo_of_checkedTape (model : Model n (Fin size)) (order : List (Fin n))
    (words : List (BraidWord n)) (tape : PackedTape) (states : List (Fin size))
    (layers : List (List (Fin size))) (initial : states[0]? = some model.identity)
    (checked : tape.check model order (states :: layers) = true)
    (refuted : packedTapeRejectsAllAtTwo n tape words = true) :
    packedRejectsAllAtTwo model order words = true := by
  have run := checkedTapeValue model order states layers tape checked words 0 model.identity initial
  simpa only [packedTapeRejectsAllAtTwo, packedRejectsAllAtTwo, run,
    sparseBatchTrace_eq model order words [model.identity] model.identity (by simp)] using refuted

open PackedMatchingArithmetic in
theorem packedRejectsAllAtTwo_sound (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    {order : List (Fin n)} {words : List (BraidWord n)}
    (conforms : ∀ w ∈ words, w.map Crossing.index = order)
    (checked : packedRejectsAllAtTwo model order words = true) (w : BraidWord n) :
    w ∉ packedUnitAtTwoForModelSparse model order words := by
  intro enrolled
  obtain ⟨listed,passes⟩ :=
    (mem_packedUnitAtTwoForModelSparse_iff model loopsBound loopEndpoint conforms w).mp enrolled
  unfold packedRejectsAllAtTwo at checked
  rw [sparseBatchTrace_eq model order words [model.identity] model.identity (by simp),
    batchTrace_correct model loopsBound loopEndpoint order words conforms] at checked
  exact allDifferent_sound words _ _ (fun _ _ => residue_small _) (fun _ _ => residue_small _)
    checked w listed passes

theorem packedRejectsAllAtTwo_complete (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    {order : List (Fin n)} {words : List (BraidWord n)}
    (conforms : ∀ w ∈ words, w.map Crossing.index = order)
    (rejected : ∀ w, w ∉ packedUnitAtTwoForModelSparse model order words) :
    packedRejectsAllAtTwo model order words = true := by
  unfold packedRejectsAllAtTwo
  rw [sparseBatchTrace_eq model order words [model.identity] model.identity (by simp),
    batchTrace_correct model loopsBound loopEndpoint order words conforms]
  apply PackedMatchingArithmetic.allDifferent_complete _ _ _
    (fun _ _ => PackedMatchingArithmetic.residue_small _) (fun _ _ => PackedMatchingArithmetic.residue_small _)
  exact fun w member equal => rejected w
    ((mem_packedUnitAtTwoForModelSparse_iff model loopsBound loopEndpoint conforms w).mpr ⟨member, equal⟩)

/-- Splitting a packed batch preserves each signing's residue check. -/
theorem mem_packedUnitAtTwoForModelSparse_append (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    {order : List (Fin n)} {left right : List (BraidWord n)}
    (conforms : ∀ w ∈ left ++ right, w.map Crossing.index = order) (w : BraidWord n) :
    w ∈ packedUnitAtTwoForModelSparse model order (left ++ right) ↔
      w ∈ packedUnitAtTwoForModelSparse model order left ∨
      w ∈ packedUnitAtTwoForModelSparse model order right := by
  have leftConforms : ∀ v ∈ left, v.map Crossing.index = order :=
    fun v member => conforms v (List.mem_append_left _ member)
  have rightConforms : ∀ v ∈ right, v.map Crossing.index = order :=
    fun v member => conforms v (List.mem_append_right _ member)
  rw [mem_packedUnitAtTwoForModelSparse_iff model loopsBound loopEndpoint conforms,
    mem_packedUnitAtTwoForModelSparse_iff model loopsBound loopEndpoint leftConforms,
    mem_packedUnitAtTwoForModelSparse_iff model loopsBound loopEndpoint rightConforms,
    List.mem_append, or_and_right]

theorem mem_packedUnitAtTwoForModel_of_unitAtTwo (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    {order : List (Fin n)} {words : List (BraidWord n)}
    (conforms : ∀ w ∈ words, w.map Crossing.index = order)
    {w : BraidWord n} (member : w ∈ words) (unit : unitAtTwo model w = true) :
    w ∈ packedUnitAtTwoForModel model order words := by
  obtain ⟨idx, row⟩ := List.mem_iff_getElem?.mp member
  apply List.mem_map.mpr
  refine ⟨(w,idx),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr row,?_⟩,rfl⟩
  simp only [batchTrace_correct model loopsBound loopEndpoint order words conforms, PackedMatchingArithmetic.lanes]
  rw [PackedDigits.digit_pack _ _ (fun x mem => by
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_trans (PackedMatchingArithmetic.residue_small _) (by decide +kernel))]
  rw [List.getElem?_map,row]
  exact beq_iff_eq.mpr (congrArg PackedMatchingArithmetic.residue (beq_iff_eq.mp unit))

/-- The packed trace for the existing five-strand certificates. -/
def packedUnitAtTwoFor (order : List (Fin 4)) (words : List (BraidWord 4)) : List (BraidWord 4) :=
  packedUnitAtTwoForModel Strands5.model order words

theorem mem_packedUnitAtTwoFor_of_unitAtTwo {order : List (Fin 4)} {words : List (BraidWord 4)}
    (conforms : ∀ w ∈ words, w.map Crossing.index = order)
    {w : BraidWord 4} (member : w ∈ words) (unit : unitAtTwo Strands5.model w = true) :
    w ∈ packedUnitAtTwoFor order words :=
  mem_packedUnitAtTwoForModel_of_unitAtTwo Strands5.model Strands5.loops_le_one capLoop_target conforms member unit

end Jones.BoundaryMatchingTransfer
