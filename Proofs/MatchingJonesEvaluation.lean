import Proofs.PackedMatchingArithmetic
import Proofs.MatchingTable5
import Proofs.BoundaryMatchingTransfer
import Proofs.TwoPassJonesEvaluation
import Proofs.FiniteRingSum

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

private def traceBatch (model : Model n (Fin size)) (m : Fin size) :
    List (Fin n) → List (BraidWord n × Int)
  | [] => [([],scaledClose n (model.closes m))]
  | i :: is =>
    let (loops,target) := model.appendSmoothing m (i,true)
    mix i loops (traceBatch model m is) (traceBatch model target is)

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
  | nil => simp only [traceBatch, signings, List.map_cons, List.map_nil, traceValue, traceVector,
      List.foldr_nil, lookup_ofFn]
  | cons i is ih =>
    simp only [traceBatch, signings, ih]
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
private def batchPositive (w : BraidWord 4) : Bool :=
  w.head?.any fun c => c.sign == .positive

open PackedMatchingArithmetic in
private def batchTrace : List (Fin 4) → List (BraidWord 4) → Array Nat
  | [], words => Array.ofFn fun m : Fin 42 =>
    lanes words fun _ => residue (scaledClose 4 (Strands5.model.closes m))
  | index :: order, words =>
    let tail := batchTrace order (words.map List.tail)
    let positive := lanes words fun w => mask (batchPositive w)
    let negative := lanes words fun w => mask (!batchPositive w)
    let guards := lanes words fun _ => payload
    Array.ofFn fun m : Fin 42 =>
      let (loops, target) := Strands5.model.appendSmoothing m (index, true)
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

private theorem batchLookup (f : Fin 42 → Nat) (m : Fin 42) :
    (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_ofFn]

open PackedMatchingArithmetic in
private theorem batchTrace_correct (order : List (Fin 4)) (words : List (BraidWord 4))
    (conforms : ∀ w ∈ words, w.map Crossing.index = order) (m : Fin 42) :
    (batchTrace order words)[m.val]! = lanes words fun w =>
      residue (traceVector Strands5.model w)[m.val]! := by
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
    let smoothing := Strands5.model.appendSmoothing m (index,true)
    let val (j : Fin 42) (w : BraidWord 4) : Nat := residue (traceVector Strands5.model w.tail)[j.val]!
    have foldAt (j : Fin 42) :
        (batchTrace rest (words.map List.tail))[j.val]! = lanes words (val j) := by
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
          (residue (traceVector Strands5.model tail)[m.val]!)
          (residue (traceVector Strands5.model tail)[smoothing.2.val]!) =
            residue (16 * (traceVector Strands5.model tail)[m.val]! +
              scaledCup s smoothing.1 * (traceVector Strands5.model tail)[smoothing.2.val]!)
        rw [nonLoopDigit_residue, loopFree]
        cases s <;> rfl
    · change (if smoothing.1 = 0 then
        nonLoop (lanes words fun w => mask (batchPositive w))
          (lanes words fun w => mask (!batchPositive w)) (lanes words (val m))
          (lanes words (val smoothing.2))
        else PackedMatchingArithmetic.loop (lanes words fun _ => payload) (lanes words fun w => mask (batchPositive w))
          (lanes words fun w => mask (!batchPositive w)) (lanes words (val m))) = _
      have endpoint : smoothing.2 = m := capLoop_target m index loopFree
      have oneLoop : smoothing.1 = 1 := by
        have lim : smoothing.1 ≤ 1 := Strands5.loops_le_one m index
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
        change loopDigit (s == .positive) (residue (traceVector Strands5.model tail)[m.val]!) =
          residue (16 * (traceVector Strands5.model tail)[m.val]! +
            scaledCup s smoothing.1 * (traceVector Strands5.model tail)[smoothing.2.val]!)
        rw [loopDigit_residue, endpoint, oneLoop]
        congr 1
        cases s <;> simp [scaledCup] <;> omega

/-- Filter signings of one five-strand order by checking their mod-two-power
matching traces in a packed vector. -/
def packedUnitAtTwoFor (order : List (Fin 4)) (words : List (BraidWord 4)) : List (BraidWord 4) :=
  let v := (batchTrace order words)[Strands5.model.identity.val]!
  (words.zipIdx.filter fun (w,j) => PackedDigits.digit PackedMatchingArithmetic.laneWidth v j ==
    PackedMatchingArithmetic.residue (-17 * (4 : Int)^4 * denominator w)).map Prod.fst

theorem mem_packedUnitAtTwoFor_of_unitAtTwo {order : List (Fin 4)} {words : List (BraidWord 4)}
    (conforms : ∀ w ∈ words, w.map Crossing.index = order)
    {w : BraidWord 4} (member : w ∈ words) (unit : unitAtTwo Strands5.model w = true) :
    w ∈ packedUnitAtTwoFor order words := by
  obtain ⟨idx, row⟩ := List.mem_iff_getElem?.mp member
  apply List.mem_map.mpr
  refine ⟨(w,idx),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr row,?_⟩,rfl⟩
  simp only [batchTrace_correct order words conforms, PackedMatchingArithmetic.lanes]
  rw [PackedDigits.digit_pack _ _ (fun x mem => by
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_trans (PackedMatchingArithmetic.residue_small _) (by decide +kernel))]
  rw [List.getElem?_map,row]
  exact beq_iff_eq.mpr (congrArg PackedMatchingArithmetic.residue (beq_iff_eq.mp unit))

/-! The exact trace can also be evaluated by joining two reusable halves. -/

open FiniteRingSum

private def pairAtTwo (left : Vector Int size) (right : Array Int) : Int :=
  sumOver (List.finRange size) (fun i => left.get i * right[i.val]!)

private def addEntry (v : Vector Int size) (i : Fin size) (value : Int) : Vector Int size :=
  v.set i.val (v.get i + value) i.isLt

private theorem pairAtTwo_addEntry (left : Vector Int size) (right : Array Int)
    (i : Fin size) (value : Int) :
    pairAtTwo (addEntry left i value) right = pairAtTwo left right + value * right[i.val]! := by
  have entry (j : Fin size) : (addEntry left i value).get j * right[j.val]! =
      left.get j * right[j.val]! + (if j = i then value * right[j.val]! else 0) := by
    change (addEntry left i value)[j.val] * _ = _
    rw [addEntry, Vector.getElem_set]
    by_cases same : j = i
    · subst j
      simp [Int.add_mul]
    · have different : i.val ≠ j.val := fun h => same (Fin.ext h.symm)
      simp [different,same] <;> rfl
  simp only [pairAtTwo, entry, sumOver_add, sumOver_single _ i _ (List.nodup_finRange size),
    List.mem_finRange, ite_true]

private def pushFrom (model : Model n (Fin size)) (c : Crossing n) (left : Vector Int size)
    (total : Vector Int size) (source : Fin size) : Vector Int size :=
  let (loops, target) := model.appendSmoothing source (c.index, true)
  addEntry (addEntry total source (16 * left.get source)) target (scaledCup c.sign loops * left.get source)

private theorem pairAtTwo_pushFrom (model : Model n (Fin size)) (c : Crossing n)
    (left total : Vector Int size) (right : Array Int) (source : Fin size) :
    pairAtTwo (pushFrom model c left total source) right =
      pairAtTwo total right + left.get source * (vectorStep model c right)[source.val]! := by
  simp only [pushFrom, vectorStep, pairAtTwo_addEntry, lookup_ofFn]
  grind

private def forwardStep (model : Model n (Fin size)) (left : Vector Int size) (c : Crossing n) :
    Vector Int size :=
  (List.finRange size).foldl (pushFrom model c left) (Vector.replicate size 0)

private theorem pairAtTwo_forwardStep (model : Model n (Fin size)) (c : Crossing n)
    (left : Vector Int size) (right : Array Int) :
    pairAtTwo (forwardStep model left c) right = pairAtTwo left (vectorStep model c right) := by
  have fold (indices : List (Fin size)) (total : Vector Int size) :
      pairAtTwo (indices.foldl (pushFrom model c left) total) right =
        pairAtTwo total right + sumOver indices (fun i => left.get i * (vectorStep model c right)[i.val]!) := by
    induction indices generalizing total with
    | nil => simp [sumOver]
    | cons i indices ih =>
      simp only [List.foldl_cons, ih, pairAtTwo_pushFrom, sumOver, List.foldr_cons, Int.add_assoc]
  have zero : pairAtTwo (Vector.replicate size 0) right = 0 := by
    have entry (i : Fin size) : (Vector.replicate size (0 : Int)).get i = 0 := by
      change (Vector.replicate size (0 : Int))[i.val] = 0
      simp
    simp only [pairAtTwo, entry, Int.zero_mul, sumOver_zero]
  rw [forwardStep, fold, zero, Int.zero_add]
  rfl

private def initialForward (m : Fin size) : Vector Int size :=
  Vector.ofFn fun i => if i = m then 1 else 0

private theorem pairAtTwo_initial (m : Fin size) (right : Array Int) :
    pairAtTwo (initialForward m) right = right[m.val]! := by
  have entry (i : Fin size) : (initialForward m).get i * right[i.val]! = if i = m then right[i.val]! else 0 := by
    change (initialForward m)[i.val] * _ = _
    rw [initialForward, Vector.getElem_ofFn]
    split <;> simp
  simp only [pairAtTwo, entry, sumOver_single _ m _ (List.nodup_finRange size), List.mem_finRange, ite_true]

private theorem pairAtTwo_forwardWord (model : Model n (Fin size)) (u v : BraidWord n)
    (left : Vector Int size) :
    pairAtTwo (u.foldl (forwardStep model) left) (traceVector model v) =
      pairAtTwo left (traceVector model (u ++ v)) := by
  induction u generalizing left with
  | nil => rfl
  | cons c u ih =>
    rw [List.foldl_cons, ih, pairAtTwo_forwardStep]
    rfl

/-- Reusable prefix values and normalization factor at bracket parameter two. -/
def prefixAtTwo (model : Model n (Fin size)) (w : BraidWord n) : Vector Int size × Int :=
  (w.foldl (forwardStep model) (initialForward model.identity), denominator w)

/-- Reusable suffix values and normalization factor at bracket parameter two. -/
def suffixAtTwo (model : Model n (Fin size)) (w : BraidWord n) : Array Int × Int :=
  (traceVector model w, denominator w)

/-- The unit test after a prefix and suffix have been computed independently. -/
def unitAtTwoFromHalves (gaps : Nat) (left : Vector Int size × Int) (right : Array Int × Int) : Bool :=
  pairAtTwo left.1 right.1 == -17 * (4 : Int)^gaps * (left.2 * right.2)

theorem unitAtTwoFromHalves_correct (model : Model n (Fin size)) (u v : BraidWord n) :
    unitAtTwoFromHalves n (prefixAtTwo model u) (suffixAtTwo model v) = unitAtTwo model (u ++ v) := by
  have scale : denominator (u ++ v) = denominator u * denominator v := by
    simp only [denominator, List.map_append, List.prod_append]
  simp only [unitAtTwoFromHalves, prefixAtTwo, suffixAtTwo, pairAtTwo_forwardWord, pairAtTwo_initial,
    unitAtTwo, scale]

open PackedDigits PackedMatchingArithmetic

-- Each lane sums 42 products of two residues smaller than 2^128.
private abbrev halfLaneWidth : Nat := 262

private def suffixLanes (suffixes : List α) (values : α → Array Int) : Array Nat :=
  Array.ofFn fun i : Fin 42 => pack halfLaneWidth (suffixes.map fun s => residue (values s)[i.val]!)

private def halfPair (left : Vector Int 42) (right : Array Int) (indices : List (Fin 42)) : Nat :=
  indices.foldr (fun i total => residue (left.get i) * residue right[i.val]! + total) 0

private def halfPairs (left : Vector Int 42) (rightLanes : Array Nat) (indices : List (Fin 42)) : Nat :=
  indices.foldr (fun i total => residue (left.get i) * rightLanes[i.val]! + total) 0

private theorem halfPairs_pack (left : Vector Int 42) (suffixes : List α) (values : α → Array Int)
    (indices : List (Fin 42)) :
    halfPairs left (suffixLanes suffixes values) indices =
      pack halfLaneWidth (suffixes.map fun s => halfPair left (values s) indices) := by
  induction indices with
  | nil =>
    change 0 = pack halfLaneWidth (suffixes.map fun _ => 0)
    induction suffixes with
    | nil => rfl
    | cons s suffixes ih => simp only [List.map_cons, pack, ← ih, Nat.mul_zero, Nat.add_zero]
  | cons i indices ih =>
    have lane : (suffixLanes suffixes values)[i.val]! =
        pack halfLaneWidth (suffixes.map fun s => residue (values s)[i.val]!) := by
      rw [suffixLanes, getElem!_pos _ _ (by simp), Array.getElem_ofFn]
    simp only [halfPair, halfPairs, List.foldr_cons] at ih ⊢
    rw [lane, ← pack_mul, List.map_map, ih, pack_map_add]
    rfl

private theorem halfPair_bound (left : Vector Int 42) (right : Array Int)
    (indices : List (Fin 42)) : halfPair left right indices ≤ indices.length * (payload*payload) := by
  induction indices with
  | nil => simp [halfPair]
  | cons i rest ih =>
    have mulBound : residue (left.get i) * residue right[i.val]! ≤ payload*payload :=
      Nat.mul_le_mul (Nat.le_of_lt (residue_small _)) (Nat.le_of_lt (residue_small _))
    change residue (left.get i) * residue right[i.val]! + halfPair left right rest ≤ _
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (rest.length * (payload*payload))]
    exact Nat.add_le_add mulBound ih

private theorem halfPair_mod (left : Vector Int 42) (right : Array Int)
    (indices : List (Fin 42)) : halfPair left right indices % payload =
      residue (sumOver indices fun i => left.get i * right[i.val]!) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    let tail := sumOver rest fun j => left.get j * right[j.val]!
    have add := residue_linear 1 1 (left.get i * right[i.val]!) tail
    change ((residue (left.get i)*residue right[i.val]! + halfPair left right rest) % payload) =
      residue (left.get i * right[i.val]! + tail)
    rw [Nat.add_mod, residue_mul, ih]
    simpa only [Nat.one_mul, Int.ofNat_one, Int.one_mul] using add

private theorem halfPairs_digit {suffixes : List α} {values : α → Array Int}
    (left : Vector Int 42) {j : Nat} {s : α} (atIndex : suffixes[j]? = some s) :
    digit halfLaneWidth (halfPairs left (suffixLanes suffixes values) (List.finRange 42)) j % payload =
      residue (pairAtTwo left (values s)) := by
  rw [halfPairs_pack, digit_pack, List.getElem?_map, atIndex]
  · exact halfPair_mod left (values s) _
  · intro digitValue member
    obtain ⟨s',_,rfl⟩ := List.mem_map.mp member
    exact Nat.lt_of_le_of_lt (halfPair_bound _ _ _) (by decide +kernel)

/-- Screen the product of two word lists by packing the suffixes into independent residues. -/
def packedUnitAtTwoPairs (model : Model n (Fin 42)) (prefixes suffixes : List (BraidWord n)) :
    List (BraidWord n × BraidWord n) :=
  let right := suffixes.map fun w => (w,suffixAtTwo model w)
  let packed := suffixLanes right (fun s => s.2.1)
  prefixes.flatMap fun u =>
    let left := prefixAtTwo model u
    let v := halfPairs left.1 packed (List.finRange 42)
    right.zipIdx.filterMap fun ((w,b),j) =>
      if digit halfLaneWidth v j % payload == residue (-17 * (4 : Int)^n * (left.2*b.2)) then
        some (u,w)
      else none

/-- Every pair with unit evaluation at bracket parameter two survives the packed screen. -/
theorem mem_packedUnitAtTwoPairs_of_unitAtTwo (model : Model n (Fin 42))
    {prefixes suffixes : List (BraidWord n)} {u v : BraidWord n}
    (up : u ∈ prefixes) (vp : v ∈ suffixes) (unit : unitAtTwo model (u ++ v) = true) :
    (u,v) ∈ packedUnitAtTwoPairs model prefixes suffixes := by
  let right := suffixes.map fun w => (w,suffixAtTwo model w)
  let left := prefixAtTwo model u
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp (List.mem_map_of_mem (f := fun w => (w,suffixAtTwo model w)) vp)
  have pairAt : right[j]? = some (v,suffixAtTwo model v) := atIndex
  have split := unitAtTwoFromHalves_correct model u v
  rw [unit] at split
  have expected : pairAtTwo left.1 (suffixAtTwo model v).1 =
      -17 * (4 : Int)^n * (left.2*(suffixAtTwo model v).2) := beq_iff_eq.mp split
  apply List.mem_flatMap.mpr
  refine ⟨u,up,List.mem_filterMap.mpr ⟨((v,suffixAtTwo model v),j), List.mk_mem_zipIdx_iff_getElem?.mpr pairAt,?_⟩⟩
  change (if digit halfLaneWidth (halfPairs left.1 (suffixLanes right (fun s => s.2.1)) (List.finRange 42)) j % payload ==
      residue (-17 * (4 : Int)^n * (left.2*(suffixAtTwo model v).2)) then some (u,v) else none) = some (u,v)
  rw [halfPairs_digit left.1 pairAt, expected]
  simp

/-! Batch all signings of the same order without building the individual words. -/

private def choiceSign (p : Bool) : Sign := if p then .positive else .negative

private def signingCube : List (Fin 4) → List (BraidWord 4)
  | [] => [[]]
  | i :: order =>
    let tail := signingCube order
    (tail.map (⟨i,.positive⟩ :: ·)) ++ (tail.map (⟨i,.negative⟩ :: ·))

private theorem signingCube_length (order : List (Fin 4)) : (signingCube order).length = 2^order.length := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    simp only [signingCube, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ,
      Nat.mul_two]

private def joinCube (depth lower upper : Nat) : Nat := lower + (upper <<< (laneWidth*2^depth))

private theorem signingCube_lanes (i : Fin 4) (order : List (Fin 4)) (f : BraidWord 4 → Nat) :
    lanes (signingCube (i::order)) f = joinCube order.length
      (lanes (signingCube order) fun w => f (⟨i,.positive⟩ :: w))
      (lanes (signingCube order) fun w => f (⟨i,.negative⟩ :: w)) := by
  simp only [lanes, signingCube, List.map_append, List.map_map, Function.comp_def, pack_append,
    List.length_map, signingCube_length, joinCube]

private def cubeStep (full guards : Nat) (p : Bool) (loops direct cap : Nat) : Nat :=
  let positive := if p then full else 0
  let negative := if !p then full else 0
  if loops = 0 then nonLoop positive negative direct cap
  else PackedMatchingArithmetic.loop guards positive negative direct

private theorem cubeStep_correct (i : Fin 4) (m : Fin 42) (order : List (Fin 4)) (p : Bool) :
    let target := Strands5.model.appendSmoothing m (i,true)
    let ws := signingCube order
    cubeStep (repeated laneWidth (payload-1) order.length) (repeated laneWidth payload order.length)
      p target.1 (lanes ws (fun w => residue (traceValue Strands5.model m w)))
      (lanes ws (fun w => residue (traceValue Strands5.model target.2 w))) =
    lanes ws fun w => residue (traceValue Strands5.model m (⟨i,choiceSign p⟩ :: w)) := by
  let target := Strands5.model.appendSmoothing m (i,true)
  let ws := signingCube order
  have size : ws.length = 2^order.length := signingCube_length order
  have masks (flag : Bool) : (if flag then repeated laneWidth (payload-1) order.length else 0) =
      lanes ws (fun _ => mask flag) := by
    cases flag <;> simp [mask, lanes_const_of_length ws order.length _ size]
  have guards := lanes_const_of_length ws order.length payload size
  let entry (k : Fin 42) (w : BraidWord 4) := residue (traceValue Strands5.model k w)
  have small (k : Fin 42) : ∀ w ∈ ws, entry k w < payload := fun w _ => residue_small _
  change cubeStep (repeated laneWidth (payload-1) order.length) (repeated laneWidth payload order.length)
    p target.1 (lanes ws (entry m)) (lanes ws (entry target.2)) =
      lanes ws (fun w => entry m (⟨i,choiceSign p⟩ :: w))
  unfold cubeStep
  rw [masks, masks, ← guards]
  by_cases zero : target.1 = 0
  · rw [ite_eq_left zero, nonLoop_correct _ _ _ _ (small m) (small target.2)]
    unfold lanes
    apply congrArg (pack laneWidth)
    apply List.map_congr_left
    intro w _
    unfold entry
    rw [nonLoopDigit_residue, traceValue_cons]
    change residue _ = residue (16 * traceValue Strands5.model m w +
      scaledCup (choiceSign p) target.1 * traceValue Strands5.model target.2 w)
    rw [zero]
    cases p <;> rfl
  · have one : target.1 = 1 := by
      have bound := Strands5.loops_le_one m i
      change target.1 ≤ 1 at bound
      omega
    have same : target.2 = m := capLoop_target m i zero
    rw [ite_eq_right zero, loop_correct _ _ _ (small m)]
    unfold lanes
    apply congrArg (pack laneWidth)
    apply List.map_congr_left
    intro w _
    unfold entry
    rw [loopDigit_residue, traceValue_cons]
    change residue _ = residue (16 * traceValue Strands5.model m w +
      scaledCup (choiceSign p) target.1 * traceValue Strands5.model target.2 w)
    rw [one, same]
    congr 1
    cases p <;> simp [scaledCup, choiceSign] <;> omega

private def cubeTrace : List (Fin 4) → Array Nat
  | [] => Array.ofFn fun m => residue (scaledClose 4 (Strands5.model.closes m))
  | i :: order =>
    let tail := cubeTrace order
    let full := repeated laneWidth (payload-1) order.length
    let guards := repeated laneWidth payload order.length
    Array.ofFn fun m =>
      let (loops,target) := Strands5.model.appendSmoothing m (i,true)
      joinCube order.length (cubeStep full guards true loops tail[m.val]! tail[target.val]!)
        (cubeStep full guards false loops tail[m.val]! tail[target.val]!)

private theorem cubeTrace_correct (order : List (Fin 4)) (m : Fin 42) :
    (cubeTrace order)[m.val]! = lanes (signingCube order) (fun w => residue (traceValue Strands5.model m w)) := by
  induction order generalizing m with
  | nil => simp [cubeTrace, signingCube, lanes, pack, traceValue, traceVector]
  | cons i order ih =>
    simp only [cubeTrace, batchLookup, ih, signingCube_lanes]
    rw [cubeStep_correct i m order true, cubeStep_correct i m order false]
    rfl

private def unitNumerator (w : BraidWord 4) : Int := -17 * (4 : Int)^4 * denominator w

private def cubeTargets : Nat → Nat
  | 0 => residue (unitNumerator [])
  | depth+1 =>
    let tail := cubeTargets depth
    let full := repeated laneWidth (payload-1) depth
    let guards := repeated laneWidth payload depth
    joinCube depth (scaleNegative 64 guards full tail) (scaleNegative 4 guards full tail)

private theorem unitNumerator_cons (c : Crossing 4) (w : BraidWord 4) :
    unitNumerator (c :: w) = (if c.sign = .positive then -64 else -4) * unitNumerator w := by
  cases h : c.sign <;> simp [unitNumerator, denominator, h] <;> omega

private theorem cubeTargets_correct (order : List (Fin 4)) :
    cubeTargets order.length = lanes (signingCube order) (fun w => residue (unitNumerator w)) := by
  induction order with
  | nil => simp [cubeTargets, signingCube, lanes, pack]
  | cons i order ih =>
    simp only [List.length_cons, cubeTargets, ih, signingCube_lanes]
    have size := signingCube_length order
    rw [← lanes_const_of_length (signingCube order) order.length payload size,
      ← lanes_const_of_length (signingCube order) order.length (payload-1) size,
      scaleNegative_correct _ _ _ (by decide), scaleNegative_correct _ _ _ (by decide)]
    simp [unitNumerator_cons]

/-- Number the signings in crossing order, with the first sign the highest bit
and a negative crossing contributing one. -/
def signingIndex : BraidWord 4 → Nat
  | [] => 0
  | c :: w => (if c.sign = .positive then 0 else 2^w.length) + signingIndex w

theorem signingIndex_lt (w : BraidWord 4) : signingIndex w < 2^w.length := by
  induction w with
  | nil => decide
  | cons c w ih =>
    cases h : c.sign <;> simp only [signingIndex, h, List.length_cons, Nat.pow_succ, Nat.mul_two,
      ite_true, ite_false, Nat.zero_add, reduceCtorEq] <;> omega

private theorem signingCube_getElem?_index (w : BraidWord 4) :
    (signingCube (w.map Crossing.index))[signingIndex w]? = some w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨index,s⟩ := c
    have length : (signingCube (w.map Crossing.index)).length = 2^w.length := by
      rw [signingCube_length, List.length_map]
    cases s
    · simp only [signingIndex, List.map_cons, signingCube, ite_true, Nat.zero_add]
      rw [List.getElem?_append_left (by simpa only [List.length_map,length] using signingIndex_lt w),
        List.getElem?_map, ih]
      rfl
    · simp only [signingIndex, List.map_cons, signingCube, reduceCtorEq, ite_false]
      rw [List.getElem?_append_right (by simp [length]), List.length_map, length, Nat.add_sub_cancel_left,
        List.getElem?_map, ih]
      rfl

theorem eq_of_signingIndex_eq {u v : BraidWord 4}
    (sameOrder : u.map Crossing.index = v.map Crossing.index)
    (sameIndex : signingIndex u = signingIndex v) : u = v := by
  have lookup := signingCube_getElem?_index u
  rw [sameOrder, sameIndex, signingCube_getElem?_index v] at lookup
  exact (Option.some.inj lookup).symm

/-- Screen the whole sign cube of an unsigned order, with one guard bit per signing. -/
def unitAtTwoCube (order : List (Fin 4)) : Nat :=
  equalLanes order.length (cubeTrace order)[Strands5.model.identity.val]! (cubeTargets order.length)

/-- The guard bit of a signing passing the exact Jones evaluation must be set. -/
theorem testBit_unitAtTwoCube_of_unitAtTwo {order : List (Fin 4)} {w : BraidWord 4}
    (conforms : w.map Crossing.index = order) (unit : unitAtTwo Strands5.model w = true) :
    (unitAtTwoCube order).testBit (laneWidth * signingIndex w + payloadWidth) = true := by
  have atIndex : (signingCube order)[signingIndex w]? = some w := by
    rw [← conforms]
    exact signingCube_getElem?_index w
  let trace (v : BraidWord 4) := residue (traceValue Strands5.model Strands5.model.identity v)
  let target (v : BraidWord 4) := residue (unitNumerator v)
  have equal : trace w = target w := congrArg residue (beq_iff_eq.mp unit)
  rw [unitAtTwoCube, cubeTrace_correct, cubeTargets_correct]
  change (equalLanes order.length (lanes (signingCube order) trace)
    (lanes (signingCube order) target)).testBit (laneWidth * signingIndex w + payloadWidth) = true
  rw [equalLanes_correct _ _ _ _ (signingCube_length order)
    (fun v _ => residue_small _) (fun v _ => residue_small _)]
  rw [testBit_guard_lane _ _ (fun v _ => by split <;> decide +kernel) atIndex]
  change (if trace w = target w then payload else 0).testBit payloadWidth = true
  rw [ite_eq_left equal]
  exact Nat.testBit_two_pow_self

end Jones.BoundaryMatchingTransfer
