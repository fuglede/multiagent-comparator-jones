import Proofs.ProjectionNormalOrder
import Proofs.BraidReductionReplay

/-! A least unsigned order cannot admit a signed braid move whose
normalized result has a lower code. -/

namespace Jones.AdjacentProjection

open BraidReduction SignedArtin

private def distant (i j : Fin n) : Bool := i.val+1 < j.val || j.val+1 < i.val

private def peel : List (Fin n) → List (Nat × Fin n × List (Fin n))
  | [] => []
  | i :: is => (0,i,is) :: (peel is).filterMap fun (k,j,rest) =>
      if distant i j then some (k+1,j,i :: rest) else none

private def possibleBraids (order : List (Fin n)) : List (Edit n) :=
  (peel order).flatMap fun (i,a,afterA) =>
    (peel afterA).flatMap fun (j,b,afterB) =>
      if a.val+1 = b.val ∨ b.val+1 = a.val then
        (peel afterB).filterMap fun (k,c,_) => if c = a then some (.braid i j k) else none
      else []

private def rotate (w : List α) (cut : Nat) : List α := w.drop cut ++ w.take cut

private def lower (source target : BraidWord n) : Bool :=
  source.length == target.length &&
    (List.range target.length).any fun cut =>
      orderCode n (normalOrder n (rotate (unsigned target) cut)) < orderCode n (unsigned source)

/-- Check potential downward moves once, with every crossing positive. -/
def loweringRecipes (order : List (Fin n)) : List (List (Edit n)) :=
  let positive : BraidWord n := order.map fun i => ⟨i,.positive⟩
  ((List.range order.length).flatMap fun cut =>
    (possibleBraids (rotate order cut)).map fun edit => [.cycle cut,edit]).filter fun recipe =>
      checkTo positive (lower positive) recipe

private def applicable (w : BraidWord n) : List (Edit n) → Bool
  | [.cycle cut,.braid i j k] => braidSigns (rotate w cut) i j k
  | _ => false

/-- Only three sign lookups are needed for a prechecked downward move. -/
def noApplicableRecipe (w : BraidWord n) (recipes : List (List (Edit n))) : Bool :=
  recipes.all fun recipe => !(applicable w recipe)

private theorem lower_congr {u v p q : BraidWord n}
    (source : u.map Crossing.index = v.map Crossing.index)
    (target : p.map Crossing.index = q.map Crossing.index) :
    lower u p = lower v q := by
  have sourceSize : u.length = v.length := by simpa using congrArg List.length source
  have targetSize : p.length = q.length := by simpa using congrArg List.length target
  have sourceCode : unsigned u = unsigned v := by
    simpa only [unsigned,List.map_map,Function.comp_def] using congrArg (List.map Fin.val) source
  have targetCode : unsigned p = unsigned q := by
    simpa only [unsigned,List.map_map,Function.comp_def] using congrArg (List.map Fin.val) target
  simp only [lower,sourceSize,targetSize,sourceCode,targetCode]

private theorem applicable_sound (w : BraidWord n) (recipe : List (Edit n))
    (listed : recipe ∈ loweringRecipes (w.map Crossing.index)) (works : applicable w recipe = true) :
    checkTo w (lower w) recipe = true := by
  let positive : BraidWord n := (w.map Crossing.index).map fun i => ⟨i,.positive⟩
  have positiveChecked : checkTo positive (lower positive) recipe = true := (List.mem_filter.mp listed).2
  have indices : positive.map Crossing.index = w.map Crossing.index := by
    simp [positive,List.map_map,Function.comp_def]
  match recipe with
  | [.cycle cut,.braid i j k] =>
    exact checkTo_cycle_braid_of_signs indices cut i j k
      (fun _ _ h => lower_congr indices h) positiveChecked works
  | [] | [_] | [.cycle _, .cycle _] | [.cycle _, .exposeCycle _] |
      [.cycle _, .cancel _ _] | [.cycle _, .insert _ _] |
      [.exposeCycle _, _] | [.braid _ _ _, _] | [.cancel _ _, _] | [.insert _ _, _] |
      _ :: _ :: _ :: _ =>
    simp [applicable] at works

private theorem not_lower_at {w v : BraidWord n} (least : IsLeastNormal w)
    (move : MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩) (size : w.length = v.length) (cut : Nat)
    (smaller : orderCode n (normalOrder n (rotate (unsigned v) cut)) < orderCode n (unsigned w)) :
    False := by
  let r := rotate v cut
  have cycle : MarkovEquivalent ⟨n,v⟩ ⟨n,r⟩ := by
    have step := MarkovStep.cycle (v.take cut) (v.drop cut)
    rw [List.take_append_drop] at step
    exact .step step
  have length : r.length = w.length := by
    simp only [r,rotate,List.length_append,List.length_drop,List.length_take]
    omega
  have bounded : ∀ i ∈ unsigned r, i < n := by
    intro i member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    exact c.index.isLt
  obtain ⟨z,indices,perm,normalize⟩ := normalOrder_lift r
  have normal : IsNormal z := by
    unfold IsNormal
    rw [indices,normalOrder_idem n _ bounded]
  have bound := least z (move.trans (cycle.trans normalize.markov)) (perm.length_eq.trans length) normal
  have ordering : orderCode n (unsigned z) < orderCode n (unsigned w) := by
    rw [indices]
    simpa only [r,rotate,unsigned,List.map_append,List.map_drop,List.map_take] using smaller
  omega

private theorem not_lower {w v : BraidWord n} (least : IsLeastNormal w)
    (move : MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩) (yes : lower w v = true) : False := by
  obtain ⟨sizes,cutProof⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨cut,_,smaller⟩ := List.any_eq_true.mp cutProof
  exact not_lower_at least move (beq_iff_eq.mp sizes) cut (of_decide_eq_true smaller)

theorem noApplicableRecipe_of_least (w : BraidWord n) (least : IsLeastNormal w) :
    noApplicableRecipe w (loweringRecipes (w.map Crossing.index)) = true := by
  apply List.all_eq_true.mpr
  intro recipe listed
  cases works : applicable w recipe
  · rfl
  · obtain ⟨v,move,goal⟩ := checkTo_sound (applicable_sound w recipe listed works)
    exact False.elim (not_lower least move goal)

/-- A downward braid move and a rotation witnessing the lower target code. -/
structure LoweringHint where
  cut : Nat
  first : Nat
  second : Nat
  third : Nat
  targetCut : Nat
  deriving Repr

private def lowerAt (source target : BraidWord n) (cut : Nat) : Bool :=
  source.length == target.length &&
    decide (orderCode n (normalOrder n (rotate (unsigned target) cut)) < orderCode n (unsigned source))

private def LoweringHint.edits (h : LoweringHint) : List (Edit n) :=
  [.cycle h.cut,.braid h.first h.second h.third]

/-- Check only the supplied rotation, braid move and lower target. -/
def checkLoweringHint (order : List (Fin n)) (hint : LoweringHint) : Bool :=
  let positive : BraidWord n := order.map fun i => ⟨i,.positive⟩
  checkTo positive (fun target => lowerAt positive target hint.targetCut) hint.edits

def noApplicableHints (w : BraidWord n) (hints : List LoweringHint) : Bool :=
  hints.all fun h => !(braidSigns (rotate w h.cut) h.first h.second h.third)

private theorem lowerAt_congr {u v p q : BraidWord n} (cut : Nat)
    (source : u.map Crossing.index = v.map Crossing.index)
    (target : p.map Crossing.index = q.map Crossing.index) :
    lowerAt u p cut = lowerAt v q cut := by
  have sourceSize : u.length = v.length := by simpa using congrArg List.length source
  have targetSize : p.length = q.length := by simpa using congrArg List.length target
  have sourceCode : unsigned u = unsigned v := by
    simpa only [unsigned,List.map_map,Function.comp_def] using congrArg (List.map Fin.val) source
  have targetCode : unsigned p = unsigned q := by
    simpa only [unsigned,List.map_map,Function.comp_def] using congrArg (List.map Fin.val) target
  simp only [lowerAt,sourceSize,targetSize,sourceCode,targetCode]

/-- The signed test uses only three sign lookups for each checked hint. -/
theorem noApplicableHints_of_least (w : BraidWord n) (least : IsLeastNormal w)
    (hints : List LoweringHint) (checked : hints.all (checkLoweringHint (w.map Crossing.index)) = true) :
    noApplicableHints w hints = true := by
  apply List.all_eq_true.mpr
  intro h listed
  cases signs : braidSigns (rotate w h.cut) h.first h.second h.third
  · rfl
  · let positive : BraidWord n := (w.map Crossing.index).map fun i => ⟨i,.positive⟩
    have indices : positive.map Crossing.index = w.map Crossing.index := by
      simp [positive,List.map_map,Function.comp_def]
    have accepted : checkTo positive (fun v => lowerAt positive v h.targetCut) h.edits = true :=
      List.all_eq_true.mp checked h listed
    have lifted := checkTo_cycle_braid_of_signs indices h.cut h.first h.second h.third
      (fun _ _ same => lowerAt_congr h.targetCut indices same) accepted signs
    obtain ⟨v,move,goal⟩ := checkTo_sound lifted
    obtain ⟨size,smaller⟩ := Bool.and_eq_true_iff.mp goal
    exact False.elim (not_lower_at least move (beq_iff_eq.mp size) h.targetCut
      (of_decide_eq_true smaller))

/-- Discover hints for later checking against the same unsigned order. -/
def loweringHints (order : List (Fin n)) : List LoweringHint :=
  let positive : BraidWord n := order.map fun i => ⟨i,.positive⟩
  ((List.range order.length).flatMap fun cut =>
    (possibleBraids (rotate order cut)).filterMap fun edit =>
      match edit with
      | .braid i j k => do
        let result ← BraidReduction.replay positive [.cycle cut,edit]
        let targetCut ← (List.range result.target.length).find? fun r => lowerAt positive result.target r
        return ⟨cut,i,j,k,targetCut⟩
      | _ => none)

theorem loweringHints_checked (order : List (Fin n)) :
    (loweringHints order).all (checkLoweringHint order) = true := by
  apply List.all_eq_true.mpr
  intro hint listed
  obtain ⟨cut,_,atCut⟩ := List.mem_flatMap.mp listed
  obtain ⟨edit,_,built⟩ := List.mem_filterMap.mp atCut
  cases edit with
  | braid i j k =>
    let positive : BraidWord n := order.map fun index => ⟨index,.positive⟩
    change (do
      let result ← BraidReduction.replay positive [.cycle cut,.braid i j k]
      let targetCut ← (List.range result.target.length).find? (lowerAt positive result.target)
      return ⟨cut,i,j,k,targetCut⟩) = some hint at built
    cases replayed : BraidReduction.replay positive [.cycle cut,.braid i j k] with
    | none => simp [replayed] at built
    | some result =>
      simp only [replayed, bind, Option.bind] at built
      cases target : (List.range result.target.length).find? (lowerAt positive result.target) with
      | none => simp [target] at built
      | some targetCut =>
        simp only [target, Pure.pure, Option.some.injEq] at built
        subst hint
        change (BraidReduction.replay positive [.cycle cut,.braid i j k]).any
          (fun reached => lowerAt positive reached.target targetCut) = true
        rw [replayed, Option.any_some]
        exact List.find?_some target
  | cycle _ | exposeCycle _ | cancel _ _ | insert _ _ => simp at built

end Jones.AdjacentProjection
