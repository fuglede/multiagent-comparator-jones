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

end Jones.BoundaryMatchingTransfer
