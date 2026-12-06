import Proofs.KhovanovIntegralRankComparison
import Proofs.KhovanovUnreducedSplitting

/-! Each binary pivot produces an independent boundary. The two
marked summands transport two copies to the unreduced cube. -/

namespace Jones.Khovanov.IntegralRank

open Pivot Linearization Reduction

private theorem e_inclusion_injective {α : Type} [DecidableEq α] {d : Complex α} (e : Entry d) :
    Function.Injective e.inclusion := by
  intro u v same
  exact (e.retract_include u).symm.trans ((congrArg e.retract same).trans (e.retract_include v))

private theorem add_pivot_boundary {α : Type} [DecidableEq α] {d : Complex α}
    (e : Entry d) {k : Nat} (preimages : Fin k → Pivot.Vector e.Surviving)
    (independent : BinaryIndependent (fun i => e.reduced.d (preimages i))) :
    BinaryIndependent (fun i => d.d (Fin.cases (basis e.source) (fun j => e.inclusion (preimages j)) i)) := by
  have family : (fun i => d.d (Fin.cases (basis e.source) (fun j => e.inclusion (preimages j)) i)) =
      Fin.cases (d.d (basis e.source)) (fun j => e.inclusion (e.reduced.d (preimages j))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (e.include_chain (preimages j)).symm
  rw [family]
  apply binaryIndependent_cons
  · exact binaryIndependent_of_injective_map e.inclusion e.inclusion_zero e.inclusion_add
      (e_inclusion_injective e) independent
  · intro coeff equal
    rw [binaryCombination_map e.inclusion e.inclusion_zero e.inclusion_add] at equal
    have atTarget := congrFun equal e.target
    change e.project _ e.target = d.d (basis e.source) e.target at atTarget
    rw [e.project_target, e.nonzero] at atTarget
    contradiction

/-- The pivot count in the existing normal form is realized by an
independent family of boundaries in its original complex. -/
theorem independent_boundaries_of_reduceWithin (fuel : Nat) (c : FiniteComplex)
    (bound : c.nodes.length ≤ fuel) :
    ∃ preimages : Fin (reduceWithin fuel c bound).pivots → Pivot.Vector c.Index,
      BinaryIndependent (fun i => c.differential.d (preimages i)) := by
  induction fuel generalizing c with
  | zero =>
    cases found : c.findPivot with
    | none =>
      have size : (reduceWithin 0 c bound).pivots = 0 := by
        rw [reduceWithin.eq_1]
        split <;> simp_all
      rw [size]
      exact ⟨Fin.elim0, fun _ _ => funext (fun i => Fin.elim0 i)⟩
    | some e =>
      have size := c.remove_length e
      omega
  | succ fuel ih =>
    cases found : c.findPivot with
    | none =>
      have size : (reduceWithin (fuel+1) c bound).pivots = 0 := by
        rw [reduceWithin.eq_1]
        split <;> simp_all
      rw [size]
      exact ⟨Fin.elim0, fun _ _ => funext (fun i => Fin.elim0 i)⟩
    | some e =>
      have nextBound : (c.remove e).nodes.length ≤ fuel := by have size := c.remove_length e; omega
      have count : (reduceWithin (fuel+1) c bound).pivots = (reduceWithin fuel (c.remove e) nextBound).pivots + 1 := by
        rw [reduceWithin.eq_1]
        split
        · simp_all
        · rename_i e' h
          have same : e' = e := Option.some.inj (h.symm.trans found)
          subst e'
          rfl
      rw [count]
      obtain ⟨preimages, independent⟩ := ih (c.remove e) nextBound
      exact ⟨Fin.cases (basis e.source) (fun j => e.inclusion (preimages j)), add_pivot_boundary e preimages independent⟩

theorem independent_boundaries_of_reduce (c : FiniteComplex) :
    ∃ preimages : Fin (reduce c).pivots → Pivot.Vector c.Index,
      BinaryIndependent (fun i => c.differential.d (preimages i)) :=
  independent_boundaries_of_reduceWithin c.nodes.length c (Nat.le_refl _)

private theorem finRange_add_perm (a b : Nat) :
    (List.finRange (a+b)).Perm ((List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a)) := by
  have left : ((List.finRange a).map (Fin.castAdd b)).Nodup := by
    apply (List.pairwise_map).mpr
    apply (List.nodup_finRange a).imp
    intro i j ne eq
    exact ne (Fin.ext (congrArg (@Fin.val (a+b)) eq))
  have right : ((List.finRange b).map (Fin.natAdd a)).Nodup := by
    apply (List.pairwise_map).mpr
    exact (List.nodup_finRange b).imp (fun ne eq => ne (Fin.ext (by have h := congrArg Fin.val eq; simpa using h)))
  have both : ((List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a)).Nodup := by
    rw [List.Nodup, List.pairwise_append]
    refine ⟨left, right, ?_⟩
    intro x hx y hy eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have vals := congrArg Fin.val eq
    have bound := i.isLt
    change i.val = a + j.val at vals
    omega
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange (a+b)) both).mpr
  intro i
  simp only [List.mem_finRange, true_iff, List.mem_append, List.mem_map]
  refine Fin.addCases (fun j => .inl ?_) (fun j => .inr ?_) i
  · exact ⟨j, True.intro, rfl⟩
  · exact ⟨j, True.intro, rfl⟩

theorem binaryCombination_addCases {α : Type} {a b : Nat}
    (left : Fin a → Pivot.Vector α) (right : Fin b → Pivot.Vector α) (coeff : Fin (a+b) → Bool) :
    binaryCombination (Fin.addCases left right) coeff =
      add (binaryCombination left (fun i => coeff (Fin.castAdd b i)))
        (binaryCombination right (fun i => coeff (Fin.natAdd a i))) := by
  funext x
  unfold binaryCombination add
  rw [sum_perm (finRange_add_perm a b), sum_append, sum_map_eq, sum_map_eq]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem integralCombination_addCases {α : Type} {a b : Nat}
    (left : Fin a → α → Int) (right : Fin b → α → Int) (coeff : Fin (a+b) → Int) :
    integralCombination (Fin.addCases left right) coeff = fun x =>
      integralCombination left (fun i => coeff (Fin.castAdd b i)) x +
        integralCombination right (fun i => coeff (Fin.natAdd a i)) x := by
  funext x
  unfold integralCombination
  rw [UnreducedCube.int_sum_perm _ (finRange_add_perm a b), List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def, Fin.addCases_left, Fin.addCases_right]

private theorem differential_combination {α : Type} {k : Nat} (d : (α → Int) → α → Int)
    (mapZero : d (fun _ => 0) = fun _ => 0)
    (mapAdd : ∀ u v, d (fun t => u t + v t) = fun t => d u t + d v t)
    (mapScale : ∀ (a : Int) v, d (fun t => a * v t) = fun t => a * d v t)
    (f : Fin k → α → Int) (c : Fin k → Int) :
    d (integralCombination f c) = integralCombination (fun i => d (f i)) c := by
  have linear (indices : List (Fin k)) :
      d (fun x => (indices.map fun i => c i * f i x).sum) =
        fun x => (indices.map fun i => c i * d (f i) x).sum := by
    induction indices with
    | nil => exact mapZero
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [mapAdd, mapScale, ih]
  exact linear _

/-- Integral cocycles which are independent modulo integral boundaries.
An independent family in rational homology gives such representatives
after clearing denominators. -/
def IndependentCycleRepresentatives {α : Type} (d : (α → Int) → α → Int) {r : Nat}
    (cycles : Fin r → α → Int) : Prop :=
  (∀ i, d (cycles i) = fun _ => 0) ∧
    ∀ c w, d w = integralCombination cycles c → c = fun _ => 0

/-- Independent integral boundary directions and independent homology
representatives use at least twice the number of boundary directions plus
the number of homology representatives in the chain basis. -/
theorem boundary_rank_bound {α : Type} [DecidableEq α] (basis : List α) (complete : ∀ t, t ∈ basis)
    (d : (α → Int) → α → Int) (squareZero : ∀ v, d (d v) = fun _ => 0)
    (mapZero : d (fun _ => 0) = fun _ => 0)
    (mapAdd : ∀ u v, d (fun t => u t + v t) = fun t => d u t + d v t)
    (mapScale : ∀ (a : Int) v, d (fun t => a * v t) = fun t => a * d v t)
    {k r : Nat} (preimages : Fin k → α → Int) (independent : IntegralIndependent (fun i => d (preimages i)))
    (cycles : Fin r → α → Int) (classes : IndependentCycleRepresentatives d cycles) :
    r + 2*k ≤ basis.length := by
  have combine {j : Nat} (f : Fin j → α → Int) (c : Fin j → Int) :
      d (integralCombination f c) = integralCombination (fun i => d (f i)) c :=
    differential_combination d mapZero mapAdd mapScale f c
  let boundaries (i : Fin k) := d (preimages i)
  let family : Fin ((k+k)+r) → α → Int := Fin.addCases (Fin.addCases boundaries preimages) cycles
  have full : IntegralIndependent family := by
    intro coeff rel
    let blocks := fun i : Fin (k+k) => coeff (Fin.castAdd r i)
    let a := fun i : Fin k => blocks (Fin.castAdd k i)
    let b := fun i : Fin k => blocks (Fin.natAdd k i)
    let c := fun i : Fin r => coeff (Fin.natAdd (k+k) i)
    change integralCombination (Fin.addCases (Fin.addCases boundaries preimages) cycles) coeff = _ at rel
    rw [integralCombination_addCases, integralCombination_addCases] at rel
    change (fun x => (integralCombination boundaries a x + integralCombination preimages b x) +
      integralCombination cycles c x) = (fun _ => 0) at rel
    have derived := congrArg d rel
    rw [mapAdd, mapAdd, combine,
      combine, combine, mapZero] at derived
    have boundaryClosed : (fun i => d (boundaries i)) = fun _ _ => 0 := by
      funext i
      exact squareZero (preimages i)
    have cyclesClosed : (fun i => d (cycles i)) = fun _ _ => 0 := funext classes.1
    rw [boundaryClosed, cyclesClosed] at derived
    have zeroFamily {j : Nat} (d : Fin j → Int) :
        integralCombination (fun (_ : Fin j) (_ : α) => 0) d = (fun _ : α => 0) := by
      funext t
      have h := congrFun (integralCombination_zero (fun _ : Fin j => fun _ : α => 0)) t
      simpa [integralCombination] using h
    rw [zeroFamily, zeroFamily] at derived
    have zeroB : b = fun _ => 0 := independent b (by simpa using derived)
    rw [zeroB, integralCombination_zero] at rel
    have cycleIsBoundary : d (fun x => -1 * integralCombination preimages a x) =
        integralCombination cycles c := by
      rw [mapScale, combine]
      funext x
      have atX := congrFun rel x
      change (integralCombination boundaries a x + 0) + integralCombination cycles c x = 0 at atX
      change -1 * integralCombination boundaries a x = integralCombination cycles c x
      omega
    have zeroC := classes.2 c _ cycleIsBoundary
    rw [zeroC, integralCombination_zero] at rel
    have zeroA : a = fun _ => 0 := independent a (by simpa using rel)
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => congrFun zeroC i) j
    exact Fin.addCases (fun i' => congrFun zeroA i') (fun i' => congrFun zeroB i') i
  have count := integralIndependent_length_le basis family (fun _ t outside => (outside (complete t)).elim) full
  omega

end Jones.Khovanov.IntegralRank

namespace Jones.Khovanov.UnreducedCube

open Pivot IntegralRank

variable {n : Nat} {word : BraidWord n}

private theorem zero_of_map_add {α β : Type} (f : Pivot.Vector α → Pivot.Vector β)
    (mapAdd : ∀ u v, f (add u v) = add (f u) (f v)) : f zero = zero := by
  have h := mapAdd zero zero
  rwa [add_self, add_self] at h

/-- An independent family of reduced boundaries gives two independent
copies in the unreduced complex. -/
theorem independent_doubled_boundaries {k : Nat} (preimages : Fin k → Pivot.Vector (ConcreteCube.State word))
    (independent : BinaryIndependent (fun i => (LinearizedCube.complex word).d (preimages i))) :
    ∃ u : Fin (k+k) → Pivot.Vector (State word), BinaryIndependent (fun i => (complex word).d (u i)) := by
  let d := (LinearizedCube.complex word).d
  let family (i : Fin k) := d (preimages i)
  let left (i : Fin k) := markedSection (preimages i)
  let right (i : Fin k) := includeVector (preimages i)
  have basisEq : (fun i => (complex word).d (Fin.addCases left right i)) =
      Fin.addCases (fun i => markedSection (family i)) (fun i => includeVector (family i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left, Fin.addCases_left]
      exact markedSection_chain (preimages j)
    · rw [Fin.addCases_right, Fin.addCases_right]
      exact include_chain (preimages j)
  refine ⟨Fin.addCases left right, ?_⟩
  rw [basisEq]
  intro coeff rel
  have addInclude (u v : Pivot.Vector (ConcreteCube.State word)) :
      includeVector (add u v) = add (includeVector u) (includeVector v) := by
    funext t
    exact Bool.and_xor_distrib_left t.2 (u t.1) (v t.1)
  rw [binaryCombination_addCases, binaryCombination_map _ (zero_of_map_add _ markedSection_add) markedSection_add,
    binaryCombination_map _ (zero_of_map_add _ addInclude) addInclude] at rel
  have zeroLeft := congrArg quotientVector rel
  change add (quotientVector (markedSection _)) (quotientVector (includeVector _)) = zero at zeroLeft
  rw [quotient_markedSection, quotient_include, add_zero] at zeroLeft
  have zeroRight := congrArg markedRetraction rel
  rw [markedRetraction_add, markedRetraction_section, markedRetraction_include,
    zero_add, zero_of_map_add _ markedRetraction_add] at zeroRight
  have l := independent _ zeroLeft
  have r := independent _ zeroRight
  funext i
  exact Fin.addCases (fun j => congrFun l j) (fun j => congrFun r j) i

abbrev IndependentCycleRepresentatives (word : BraidWord n) {r : Nat} (cycles : Fin r → State word → Int) :=
  IntegralRank.IndependentCycleRepresentatives signedDifferential cycles

theorem boundary_rank_bound_of_independent_cycles {k r : Nat} (preimages : Fin k → State word → Int)
    (independent : IntegralIndependent (fun i => signedDifferential (preimages i)))
    (cycles : Fin r → State word → Int) (classes : IndependentCycleRepresentatives word cycles) :
    r + 2*k ≤ (states word).length :=
  boundary_rank_bound (states word) mem_states signedDifferential signedDifferential_square
    (signedDifferential_zero word) signedDifferential_add signedDifferential_scale preimages independent cycles classes

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.Reduction

open IntegralRank

/-- A nonzero Bockstein gives an integral boundary family larger than
the two copies of the reduced pivot family. -/
theorem integral_boundaries_of_bockstein (b : Braid) (h : (UnreducedCube.complex b.word).Homology)
    (nonzero : UnreducedCube.bockstein b.word h ≠ (UnreducedCube.complex b.word).zeroClass) :
    ∃ lifts : Fin (2 * (reduce (ofBraid b)).pivots + 1) → UnreducedCube.State b.word → Int,
      IntegralIndependent (fun i => UnreducedCube.signedDifferential (lifts i)) := by
  obtain ⟨p, independent⟩ := independent_boundaries_of_reduce (ofBraid b)
  obtain ⟨q, doubled⟩ := UnreducedCube.independent_doubled_boundaries p independent
  have size : 2 * (reduce (ofBraid b)).pivots = (reduce (ofBraid b)).pivots + (reduce (ofBraid b)).pivots := by omega
  rw [size]
  exact UnreducedCube.integral_boundary_growth_of_bockstein q doubled h nonzero

/-- The first-differential witness gives an independent integral
boundary family larger than the two copies of the reduced pivot family. -/
theorem integral_boundaries_of_checkFirstDifferential (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true) :
    ∃ lifts : Fin (2 * (reduce (ofBraid b)).pivots + 1) → UnreducedCube.State b.word → Int,
      IntegralIndependent (fun i => UnreducedCube.signedDifferential (lifts i)) := by
  obtain ⟨h, nonzero⟩ := unreduced_bockstein_nonzero_of_checkFirstDifferential b degree source target dual accepted
  exact integral_boundaries_of_bockstein b h nonzero

/-- A nonzero Bockstein leaves two fewer characteristic-zero
homology dimensions than the doubled mod-two rank. The lower bound on
the characteristic-zero side is measured by independent cocycles. -/
theorem rational_rank_deficit_of_bockstein (b : Braid) (h : (UnreducedCube.complex b.word).Homology)
    (nonzero : UnreducedCube.bockstein b.word h ≠ (UnreducedCube.complex b.word).zeroClass)
    {r : Nat} (cycles : Fin r → UnreducedCube.State b.word → Int)
    (classes : UnreducedCube.IndependentCycleRepresentatives b.word cycles) :
    r + 2 ≤ 2 * (homologyDegrees b).length := by
  obtain ⟨lifts, independent⟩ := integral_boundaries_of_bockstein b h nonzero
  have upper := UnreducedCube.boundary_rank_bound_of_independent_cycles lifts independent cycles classes
  have size := (reduce (ofBraid b)).basisSize
  have terminal : (reduce (ofBraid b)).terminal.nodes.length = (homologyDegrees b).length := by
    simp [homologyDegrees, braidNormalForm, FiniteComplex.degreeTable]
  have original : (ofBraid b).nodes.length = (ConcreteCube.states b.word).length := rfl
  rw [terminal, original] at size
  rw [UnreducedCube.states_length] at upper
  omega

theorem rational_rank_deficit_of_checkFirstDifferential (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    {r : Nat} (cycles : Fin r → UnreducedCube.State b.word → Int)
    (classes : UnreducedCube.IndependentCycleRepresentatives b.word cycles) :
    r + 2 ≤ 2 * (homologyDegrees b).length := by
  obtain ⟨h, nonzero⟩ := unreduced_bockstein_nonzero_of_checkFirstDifferential b degree source target dual accepted
  exact rational_rank_deficit_of_bockstein b h nonzero cycles classes

/-- Ten independent characteristic-zero classes and an accepted first
differential exclude reduced mod-two rank five. The classes are supplied
by integral representatives, and the rank comparison is internal. -/
theorem rank_ne_five_of_checkFirstDifferential_of_independent_cycles (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    (cycles : Fin 10 → UnreducedCube.State b.word → Int)
    (classes : UnreducedCube.IndependentCycleRepresentatives b.word cycles) :
    (homologyDegrees b).length ≠ 5 := by
  have deficit := rational_rank_deficit_of_checkFirstDifferential b degree source target dual accepted cycles classes
  omega

end Jones.Khovanov.Reduction
