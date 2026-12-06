import Proofs.ProjectionNormalOrder
import Proofs.BraidReversal
import Proofs.JonesMarkovInvariance
import Proofs.SingletonWidthReduction
import Proofs.JonesRowReversal

/-! Rotating and reflecting a braid before taking its adjacent projection normal
form gives a smaller set of unsigned orders to check. -/

namespace Jones.AdjacentProjection

open BraidOrderSymmetry HorizontalReflection ResolutionComponents SignedArtin

private def cycleOrder (n : Nat) (base other : List Nat) : Bool :=
  (List.range other.length).all fun k =>
    orderCode n base ≤ orderCode n (normalOrder n (other.drop k ++ other.take k))

/-- The order has no lower normalized rotation in either horizontal orientation. -/
def symmetryMinimum (n : Nat) (w : List Nat) : Bool :=
  cycleOrder n w w && cycleOrder n w (w.map fun i => n - (i+1))

theorem reflection_indices (w : BraidWord n) :
    unsigned (w.map reflectCrossing) = (unsigned w).map fun i => n - (i+1) := by
  simp only [unsigned,List.map_map,Function.comp_def,reflectCrossing,Fin.val_rev]

theorem knot_reflect {w : BraidWord n} (h : IsKnot ⟨n,w⟩) :
    IsKnot (reflectWord ⟨n,w⟩) := by
  change componentCount ((w.map reflectCrossing).map fun c => (c.index, Routing.crossed)) = 1
  change componentCount (w.map fun c => (c.index, Routing.crossed)) = 1 at h
  have reflected := componentCount_reflect (w.map fun c => (c.index, Routing.crossed))
  simpa only [List.map_map,Function.comp_def,reflectRow,reflectCrossing,h] using reflected

private theorem rotations_bound (base : List Nat) {w v : BraidWord n}
    (move : MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩) (size : v.length = w.length)
    (least : IsLeastNormal v) (bound : orderCode n base ≤ orderCode n (unsigned v)) :
    cycleOrder n base (unsigned w) = true := by
  apply List.all_eq_true.mpr
  intro cut _
  let rotated := w.drop cut ++ w.take cut
  have cycled : MarkovEquivalent ⟨n,w⟩ ⟨n,rotated⟩ := by
    have step := MarkovStep.cycle (w.take cut) (w.drop cut)
    rw [List.take_append_drop] at step
    exact .step step
  have length : rotated.length = w.length := by
    simp only [rotated,List.length_append,List.length_drop,List.length_take]
    omega
  have bounded : ∀ i ∈ unsigned rotated, i < n := by
    intro i member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    exact c.index.isLt
  obtain ⟨r,indices,perm,normalize⟩ := normalOrder_lift rotated
  have normal : IsNormal r := by
    unfold IsNormal
    rw [indices,normalOrder_idem n _ bounded]
  have low := Nat.le_trans bound
    (least r (move.symm.trans (cycled.trans normalize.markov))
      (perm.length_eq.trans (length.trans size.symm)) normal)
  rw [indices] at low
  exact decide_eq_true (by simpa only [rotated,unsigned,List.map_append,List.map_drop,List.map_take] using low)

/-- A least normal representative in the two horizontal orientations retains
knot closure, Jones coefficients and the unknot condition. -/
theorem leastNormalReflection (w : BraidWord n) (knot : IsKnot ⟨n,w⟩) :
    ∃ v : BraidWord n, v.length = w.length ∧ IsNormal v ∧ IsLeastNormal v ∧
      symmetryMinimum n (unsigned v) = true ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = jonesCoefficient ⟨n,w⟩ ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  obtain ⟨v,a,va,normalV,leastV⟩ := leastNormal w
  let reflected := w.map reflectCrossing
  obtain ⟨q,b,qb,normalQ,leastQ⟩ := leastNormal reflected
  have qb' : q.length = w.length := qb.trans (List.length_map _)
  have simple {u r : BraidWord n} (move : MarkovEquivalent (reflectWord ⟨n,u⟩) ⟨n,r⟩)
      (length : r.length = u.length) (lu : IsLeastNormal u) (lr : IsLeastNormal r)
      (lower : orderCode n (unsigned u) ≤ orderCode n (unsigned r)) :
      symmetryMinimum n (unsigned u) = true := by
    unfold symmetryMinimum
    apply Bool.and_eq_true_iff.mpr
    refine ⟨rotations_bound _ (.refl ⟨n,u⟩) rfl lu (Nat.le_refl _),?_⟩
    rw [← reflection_indices]
    exact rotations_bound _ move (length.trans (List.length_map _).symm) lr lower
  by_cases lower : orderCode n (unsigned v) ≤ orderCode n (unsigned q)
  · have path : MarkovEquivalent (reflectWord ⟨n,v⟩) ⟨n,q⟩ :=
      (markov_reflectWord a).symm.trans b
    exact ⟨v,va,normalV,leastV,simple path (qb'.trans va.symm) leastV leastQ lower,
      SingletonCut.isKnot_of_markov a knot,(jonesCoefficient_markov a).symm,⟨a.symm.trans,a.trans⟩⟩
  · have reverse : MarkovEquivalent ⟨n,w⟩ (reflectWord ⟨n,q⟩) := by
      simpa only [show (⟨n,reflected⟩ : Braid) = reflectWord ⟨n,w⟩ from rfl, reflectWord_twice]
        using markov_reflectWord b
    exact ⟨q,qb',normalQ,leastQ,
      simple (reverse.symm.trans a) (va.trans qb'.symm) leastQ leastV (by omega),
      SingletonCut.isKnot_of_markov b (knot_reflect knot),
      (jonesCoefficient_markov b).symm.trans (jonesCoefficient_reflect w),
      (isUnknot_reflectWord_iff _).symm.trans ⟨b.symm.trans,b.trans⟩⟩

/-- Test the normalized rotations of the reversed word in both horizontal orientations. -/
def reversalMinimum (n : Nat) (w : List Nat) : Bool :=
  cycleOrder n w w.reverse && cycleOrder n w (w.reverse.map fun i => n - (i+1))

def SameDetectionData (source target : BraidWord n) : Prop :=
  target.length = source.length ∧ IsKnot ⟨n,target⟩ ∧
    jonesCoefficient ⟨n,target⟩ = jonesCoefficient ⟨n,source⟩ ∧
    (IsUnknot ⟨n,source⟩ ↔ IsUnknot ⟨n,target⟩)

/-- The order also minimizes among words with the same knot, Jones and unknot data. -/
def IsLeastDetectionOrder (w : BraidWord n) : Prop :=
  ∀ v : BraidWord n, SameDetectionData w v → IsNormal v →
    orderCode n (unsigned w) ≤ orderCode n (unsigned v)

private theorem sameDetectionData_markov {source target next : BraidWord n}
    (data : SameDetectionData source target) (move : MarkovEquivalent ⟨n,target⟩ ⟨n,next⟩)
    (size : next.length = target.length) : SameDetectionData source next :=
  ⟨size.trans data.1, SingletonCut.isKnot_of_markov move data.2.1,
    (jonesCoefficient_markov move).symm.trans data.2.2.1,
    data.2.2.2.trans ⟨move.symm.trans,move.trans⟩⟩

private theorem sameDetectionData_reflect {source target : BraidWord n}
    (data : SameDetectionData source target) : SameDetectionData source (target.map reflectCrossing) :=
  ⟨(List.length_map _).trans data.1, knot_reflect data.2.1,
    (jonesCoefficient_reflect target).trans data.2.2.1,
    data.2.2.2.trans (isUnknot_reflectWord_iff ⟨n,target⟩).symm⟩

private theorem sameDetectionData_reverse {source target : BraidWord n}
    (data : SameDetectionData source target) : SameDetectionData source target.reverse :=
  ⟨(List.length_reverse (as := target)).trans data.1, (isKnot_reverseWord_iff ⟨n,target⟩).mpr data.2.1,
    (jonesCoefficient_reverseWord ⟨n,target⟩).trans data.2.2.1,
    data.2.2.2.trans (isUnknot_reverseWord_iff ⟨n,target⟩).symm⟩

private theorem minimizeDetectionOrder {source : BraidWord n} (target : BraidWord n)
    (data : SameDetectionData source target) (normal : IsNormal target) :
    ∃ v : BraidWord n, SameDetectionData source v ∧ IsNormal v ∧
      ∀ u : BraidWord n, SameDetectionData source u → IsNormal u →
        orderCode n (unsigned v) ≤ orderCode n (unsigned u) := by
  classical
  by_cases lower : ∃ u : BraidWord n, SameDetectionData source u ∧ IsNormal u ∧
      orderCode n (unsigned u) < orderCode n (unsigned target)
  · obtain ⟨u,newData,newNormal,less⟩ := lower
    exact minimizeDetectionOrder u newData newNormal
  · exact ⟨target,data,normal,fun u otherData otherNormal =>
      Nat.le_of_not_gt (fun less => lower ⟨u,otherData,otherNormal,less⟩)⟩
termination_by orderCode n (unsigned target)

/-- Fixed-length normal representatives can be minimized over reversal and
horizontal reflection while preserving all data needed for unknot detection. -/
theorem leastNormalReversalReflection_with_minimum (w : BraidWord n) (knot : IsKnot ⟨n,w⟩) :
    ∃ v : BraidWord n, v.length = w.length ∧ IsNormal v ∧ IsLeastNormal v ∧
      symmetryMinimum n (unsigned v) = true ∧ reversalMinimum n (unsigned v) = true ∧
      IsKnot ⟨n,v⟩ ∧ jonesCoefficient ⟨n,v⟩ = jonesCoefficient ⟨n,w⟩ ∧
      (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) ∧ IsLeastDetectionOrder v := by
  have original : SameDetectionData w w := ⟨rfl,knot,rfl,Iff.rfl⟩
  obtain ⟨initial,move,size,form,_⟩ := leastNormal w
  obtain ⟨v,data,normal,least⟩ := minimizeDetectionOrder initial
    (sameDetectionData_markov original move size) form
  have rotations (u : BraidWord n) (same : SameDetectionData w u) :
      cycleOrder n (unsigned v) (unsigned u) = true := by
    obtain ⟨r,path,length,normalR,leastR⟩ := leastNormal u
    exact rotations_bound _ path length leastR (least r (sameDetectionData_markov same path length) normalR)
  have minimum : IsLeastDetectionOrder v := by
    intro u fromV normalU
    exact least u ⟨fromV.1.trans data.1, fromV.2.1, fromV.2.2.1.trans data.2.2.1,
      data.2.2.2.trans fromV.2.2.2⟩ normalU
  refine ⟨v,data.1,normal,?_,?_,?_,data.2.1,data.2.2.1,data.2.2.2,minimum⟩
  · exact fun u path size form => least u (sameDetectionData_markov data path size) form
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨rotations v data, by
      rw [← reflection_indices]
      exact rotations _ (sameDetectionData_reflect data)⟩
  · apply Bool.and_eq_true_iff.mpr
    have reverseIndices : unsigned v.reverse = (unsigned v).reverse := by simp [unsigned]
    rw [← reverseIndices, ← reflection_indices]
    exact ⟨rotations _ (sameDetectionData_reverse data),
      rotations _ (sameDetectionData_reflect (sameDetectionData_reverse data))⟩

theorem leastNormalReversalReflection (w : BraidWord n) (knot : IsKnot ⟨n,w⟩) :
    ∃ v : BraidWord n, v.length = w.length ∧ IsNormal v ∧ IsLeastNormal v ∧
      symmetryMinimum n (unsigned v) = true ∧ reversalMinimum n (unsigned v) = true ∧
      IsKnot ⟨n,v⟩ ∧ jonesCoefficient ⟨n,v⟩ = jonesCoefficient ⟨n,w⟩ ∧
      (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  obtain ⟨v,size,normal,least,symmetry,reversal,vKnot,jones,unknot,_⟩ :=
    leastNormalReversalReflection_with_minimum w knot
  exact ⟨v,size,normal,least,symmetry,reversal,vKnot,jones,unknot⟩

end Jones.AdjacentProjection
