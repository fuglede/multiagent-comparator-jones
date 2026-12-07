import Proofs.JonesMoments

/-!
# Jones monomials of knots

The value at one depends only on the number of components. The
first moment vanishes for knots, because a crossing switch
preserves it when the oriented smoothing has two components.
-/

namespace Jones

open CoxeterBraid ExactEvaluator SparseLaurent

private def SwitchInvariant (f : Braid → Int) : Prop :=
  ∀ {n} (front back : BraidWord n) (i : Fin n),
    f ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ = f ⟨n,front ++ ⟨i,.negative⟩ :: back⟩

private def MarkovInvariant (f : Braid → Int) : Prop :=
  ∀ {a b}, MarkovEquivalent a b → f a = f b

private theorem eq_of_indices {f : Braid → Int} (switch : SwitchInvariant f)
    (front u v : BraidWord n) (same : u.map Crossing.index = v.map Crossing.index) :
    f ⟨n,front ++ u⟩ = f ⟨n,front ++ v⟩ := by
  induction u generalizing front v with
  | nil => cases v <;> simp_all
  | cons c u ih =>
    cases v with
    | nil => simp at same
    | cons d v =>
      obtain ⟨i,s⟩ := c
      obtain ⟨j,t⟩ := d
      simp only [List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,same⟩ := same
      have head : f ⟨n,front ++ ⟨i,s⟩ :: u⟩ = f ⟨n,front ++ ⟨i,t⟩ :: u⟩ := by
        cases s <;> cases t
        · rfl
        · exact switch front u i
        · exact (switch front u i).symm
        · rfl
      have tail := ih (front ++ [⟨i,t⟩]) v same
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using head.trans
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using tail)

private theorem eq_of_coxeter {f : Braid → Int} (switch : SwitchInvariant f) (markov : MarkovInvariant f)
    {u v : Word n} (move : Equivalent u v) (front back : BraidWord n) :
    f ⟨n,front ++ positiveWord u ++ back⟩ = f ⟨n,front ++ positiveWord v ++ back⟩ := by
  induction move generalizing front back with
  | refl => rfl
  | symm _ ih => exact (ih front back).symm
  | trans _ _ left right => exact (left front back).trans (right front back)
  | square i =>
    calc
      _ = f ⟨n,front ++ ⟨i,.negative⟩ :: ⟨i,.positive⟩ :: back⟩ := by
        simpa [positiveWord,List.append_assoc] using switch front (⟨i,.positive⟩ :: back) i
      _ = _ := by
        simpa [positiveWord,Sign.flip,List.append_assoc] using
          markov (.step (.artin (.context front back (.cancel i .negative))))
  | commute i j h =>
    exact markov (.step (.artin (.context front back (.commute i j h))))
  | braid i j h =>
    exact markov (.step (.artin (.context front back (.braid i j h))))
  | context _ before after ih =>
    simpa only [positiveWord,List.map_append,List.append_assoc] using
      ih (front ++ positiveWord before) (positiveWord after ++ back)

private theorem positiveWord_indices (w : Word n) : (positiveWord w).map Crossing.index = w := by
  simp [positiveWord,List.map_map,Function.comp_def]

private theorem positiveWord_widen (w : Word n) :
    positiveWord (w.map Fin.castSucc) = (positiveWord w).map Crossing.widen := by
  simp [positiveWord,List.map_map,Function.comp_def,Crossing.widen]

private theorem eq_of_invariant (f : Braid → Int) (target : Nat → Int) (start : f unknot = target 1)
    (switch : SwitchInvariant f) (markov : MarkovInvariant f)
    (unused : ∀ {n} (w : Word n), f ⟨n,positiveWord w⟩ = target (closureCount w) →
      f ⟨n+1,(positiveWord w).map Crossing.widen⟩ = target (closureCount w+1))
    (b : Braid) : f b = target (closureCount (b.word.map Crossing.index)) := by
  obtain ⟨n,w⟩ := b
  have signs : w.map Crossing.index = (positiveWord (w.map Crossing.index)).map Crossing.index :=
    (positiveWord_indices _).symm
  have forget := eq_of_indices switch [] w _ signs
  simp only [List.nil_append] at forget
  rw [forget]
  let P (n : Nat) (w : Word n) : Prop := f ⟨n,positiveWord w⟩ = target (closureCount w)
  apply closure_induction P start
  · intro n u v move h
    have same := eq_of_coxeter switch markov move [] []
    simp only [List.nil_append,List.append_nil] at same
    dsimp [P] at h ⊢
    rw [same,closureCount_equiv move,h]
  · intro n u v h
    have same := markov (.step (.cycle (positiveWord u) (positiveWord v)))
    simp only [P,positiveWord,List.map_append] at same h ⊢
    rw [same,closureCount_cycle,h]
  · intro n u h
    simpa only [P,positiveWord_widen,closureCount_unused] using unused u h
  · intro n u h
    have same := markov (.step (.stabilize (positiveWord u) .positive))
    dsimp [P] at h ⊢
    rw [closureCount_once,← h,same]
    simp [positiveWord,List.map_map,Crossing.widen,Function.comp_def]

theorem jonesAtOne_eq_components (b : Braid) :
    jonesAtOne b = (-2 : Int) ^ (closureCount (b.word.map Crossing.index)-1) := by
  apply eq_of_invariant jonesAtOne (fun k => (-2 : Int) ^ (k-1))
  · simpa using jonesAtOne_unknot
  · intro n front back i
    exact (jonesMoments_skein front back i).1
  · intro a b move
    exact jonesAtOne_congr (jonesCoefficient_markov move)
  · intro n w h
    rw [jonesAtOne_widen,h]
    have positive := closureCount_positive w
    rw [show closureCount w+1-1 = (closureCount w-1)+1 by omega,Int.pow_succ,Int.mul_comm]

theorem jonesAtOne_of_isKnot {b : Braid} (knot : IsKnot b) : jonesAtOne b = 1 := by
  rw [jonesAtOne_eq_components,(isKnot_iff_closureCount b).mp knot]
  rfl

/-- The Jones value at one is one exactly for a knot closure. -/
theorem jonesAtOne_eq_one_iff_isKnot (b : Braid) : jonesAtOne b = 1 ↔ IsKnot b := by
  constructor
  · intro value
    rw [jonesAtOne_eq_components] at value
    have power : (2 : Nat)^(closureCount (b.word.map Crossing.index)-1) = 2^0 := by
      have absolute := congrArg Int.natAbs value
      rw [Int.natAbs_pow,show (-2 : Int).natAbs = 2 by decide,show (1 : Int).natAbs = 1 by decide] at absolute
      simpa only [Nat.pow_zero] using absolute
    have exponent := (Nat.pow_right_inj (by decide : 1 < 2)).mp power
    have positive := closureCount_positive (b.word.map Crossing.index)
    exact (isKnot_iff_closureCount b).mpr (by omega)
  · exact jonesAtOne_of_isKnot

/-- A braid with unit Jones polynomial has one component. -/
theorem isKnot_of_unitJones {b : Braid} (unit : jonesCoefficient b = oneCoefficient) : IsKnot b := by
  apply (jonesAtOne_eq_one_iff_isKnot b).mp
  have same := jonesAtOne_congr
    (unit.trans (jonesCoefficient_eq_one_of_isUnknot (.refl unknot)).symm)
  exact same.trans jonesAtOne_unknot

open Classical in
private noncomputable def knotMoment (b : Braid) : Int :=
  if IsKnot b then jonesFirstMoment b else 0

private theorem knotMoment_switch : SwitchInvariant knotMoment := by
  intro n front back i
  classical
  let p : Braid := ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
  let m : Braid := ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
  change knotMoment p = knotMoment m
  have equallyKnot : IsKnot p ↔ IsKnot m := by simp [p,m,IsKnot,List.map_append]
  by_cases knot : IsKnot p
  · have knotM := equallyKnot.mp knot
    have moment := (jonesMoments_skein front back i).2
    change jonesFirstMoment p - jonesFirstMoment m =
      -4 * jonesAtOne ⟨n,front ++ back⟩ - 8 * jonesAtOne p at moment
    rw [jonesAtOne_of_isKnot knot,jonesAtOne_eq_components,
      closureCount_delete_crossing front back ⟨i,.positive⟩ knot] at moment
    simp only [knotMoment,knot,knotM,ite_true]
    have h : (-2 : Int) ^ (2 - 1 : Nat) = -2 := by decide
    rw [h] at moment
    omega
  · have notKnot : ¬ IsKnot m := fun k => knot (equallyKnot.mpr k)
    simp only [knotMoment,knot,notKnot,ite_false]

private theorem knotMoment_markov : MarkovInvariant knotMoment := by
  intro a b move
  classical
  have same := closureCount_markov move
  have parity : IsKnot a ↔ IsKnot b := by rw [isKnot_iff_closureCount,isKnot_iff_closureCount,same]
  rw [knotMoment,knotMoment,parity,jonesFirstMoment_congr (jonesCoefficient_markov move)]

/-- Every knot's first Jones moment at one is zero. -/
theorem jonesFirstMoment_of_isKnot {b : Braid} (knot : IsKnot b) : jonesFirstMoment b = 0 := by
  classical
  have eq := eq_of_invariant knotMoment (fun _ => 0) (by simp [knotMoment,jonesFirstMoment_unknot])
    knotMoment_switch knotMoment_markov (by
      intro n w _
      have count : closureCount (((positiveWord w).map Crossing.widen).map Crossing.index) =
          closureCount w + 1 := by
        rw [← positiveWord_widen,positiveWord_indices,closureCount_unused]
      have nonKnot : ¬ IsKnot ⟨n+1,(positiveWord w).map Crossing.widen⟩ := by
        rw [isKnot_iff_closureCount]
        change closureCount (((positiveWord w).map Crossing.widen).map Crossing.index) ≠ 1
        have := closureCount_positive w
        omega
      simp [knotMoment,nonKnot]) b
  simpa only [knotMoment,knot,ite_true] using eq

/-- A monomial Jones polynomial of a knot is necessarily the constant one. -/
theorem jones_monomial_eq_one {b : Braid} (knot : IsKnot b) (d a : Int)
    (monomial : ∀ e, jonesCoefficient b e = if e = d then a else 0) :
    jonesCoefficient b = oneCoefficient := by
  have coeff : coefficient (referencePolynomial b) = coefficient [(d,a)] := by
    funext e
    rw [referencePolynomial_correct,monomial]
    simp [coefficient]
  have value : jonesAtOne b = a := (atOne_congr coeff).trans (atOne_single _ _)
  have moment : jonesFirstMoment b = d*a := (firstMoment_congr coeff).trans (firstMoment_single _ _)
  have aOne : a = 1 := value.symm.trans (jonesAtOne_of_isKnot knot)
  have dZero : d = 0 := by
    rw [aOne,Int.mul_one,jonesFirstMoment_of_isKnot knot] at moment
    exact moment.symm
  funext e
  rw [monomial,aOne,dZero,oneCoefficient]

end Jones
