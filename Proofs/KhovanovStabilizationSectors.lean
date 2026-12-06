import Proofs.BarNatanStabilizationVertical

/-! The vertical and cap-cup coordinates of the stabilization differential. -/

namespace Jones.Khovanov.StabilizationColors

open ConcreteCube BarNatan Pivot ComponentGraph ResolutionComponents ChainBasis
open BarNatanLocalAlgebra (changeBasis)
open BarNatanBasisChange (changeCube coefficient)
open BarNatanConjugation (fiber mem_fiber fiber_nodup changeCube_eq_transform transform)
open Linearization (sum sum_perm sum_map_eq sum_congr sum_xor)

variable {n : Nat} (w : BraidWord n)

/-- In the cap-cup resolution the new strand takes the old rightmost color. -/
def capCupData (s : State w) : Data w := ⟨s, s.color (0, n), true, fun _ => rfl⟩

def capCup (sign : Sign) (s : State w) : State (rightWord w sign) := stabilize w sign (capCupData w s)

/-- The cap-cup state changes both normalized homological degree and writhe by
the sign of the new crossing, and preserves the old label weight. -/
theorem capCup_quantum (sign : Sign) (s : State w) :
    (capCup w sign s).bidegree.2 = s.bidegree.2 + sign.exponent + sign.exponent := by
  let rs := rows w s.bits
  let t := capCup w sign s
  have labels : ∀ x ∈ closedVertices (n+1) (rs.length+1), t.color x =
      if x.2 = n+1 then s.color (0,n) else if x.1 = rs.length+1 then s.color (0,x.2) else s.color x := by
    intro x member
    have grid : x ∈ closedVertices (n+1) (w.length+1) := by simpa [rs, rows] using member
    change (stabilize w sign (capCupData w s)).color x = _
    rw [stabilize_color]
    change (extendColor w s.color (s.color (0,n))) x = _
    have length : rs.length = w.length := by simp [rs, rows]
    obtain ⟨row, _⟩ := mem_closedVertices.mp grid
    simp only [extendColor, grid, ite_true, length]
    by_cases col : x.2 = n+1
    · simp [col]
    · by_cases bot : x.1 = w.length+1
      · simp [col, bot, show ¬ w.length+1 ≤ w.length by omega]
      · simp [col, bot, show x.1 ≤ w.length by omega]
  have weights := StabilizationSmoothing.totalWeight_stabilize_capCup rs s.color t.color s.colored labels
  have ht := labelDegree_of_circleWeight t
  have hs := labelDegree_of_circleWeight s
  change labelDegree t.labels = Khovanov.ResolutionLabelDegree.totalWeight
    (closedComponents (rows (rightWord w sign) t.bits)) t.color + 1 at ht
  change labelDegree s.labels = Khovanov.ResolutionLabelDegree.totalWeight (closedComponents rs) s.color + 1 at hs
  change quantumShift (rightWord w sign) t.height + labelDegree t.labels =
    quantumShift w s.height + labelDegree s.labels + sign.exponent + sign.exponent
  have extendedRows : rows (rightWord w sign) t.bits =
      rs.map StabilizationSmoothing.widenRow ++ [(Fin.last n, .capCup)] := rows_stabilize w sign (capCupData w s)
  rw [ht, hs, extendedRows, weights]
  have hom : homologicalDegree (rightWord w sign) t.height = homologicalDegree w s.height + sign.exponent :=
    stabilize_homological w sign (capCupData w s)
  simp only [quantumShift, hom, writhe_rightWord]
  omega

theorem state_cases (sign : Sign) (t : State (rightWord w sign)) :
    (∃ s b, t = vertical w sign s b) ∨ ∃ s, t = capCup w sign s := by
  let d := recover w sign t
  have recoverT : stabilize w sign d = t := stabilize_recover w sign t
  cases cup : d.cup
  · apply Or.inl
    refine ⟨d.source, d.extra, recoverT.symm.trans ?_⟩
    exact congrArg (stabilize w sign) (data_ext _ _ rfl rfl cup)
  · apply Or.inr
    refine ⟨d.source, recoverT.symm.trans ?_⟩
    exact congrArg (stabilize w sign) (data_ext _ _ rfl (d.admissible cup) cup)

private theorem old_capCup (s : State w) (i : Fin w.length) :
    setOld (capCupData w s) i false = capCupData w (setState s i false) := by
  refine data_ext (setOld (capCupData w s) i false) (capCupData w (setState s i false)) rfl ?_ rfl
  change s.color (0, n) = (setState s i false).color (0, n)
  rw [setState_color]

theorem differential_positive_vertical (v : Vector (State (rightWord w .positive))) (s : State w) (b : Bool) :
    differential v (vertical w .positive s b) = differential (fun t => v (vertical w .positive t b)) s := by
  let d : Data w := ⟨s, b, false, fun eq => (Bool.false_ne_true eq).elim⟩
  change differential v (stabilize w .positive d) = _
  rw [differential_stabilize]
  have off : downFlag (stabilize w .positive d) (lastIndex w .positive) = false := by
    rw [downFlag, stabilize_last_bit]
    rfl
  rw [off, Bool.false_and, Bool.xor_false]
  rfl

theorem differential_negative_capCup (v : Vector (State (rightWord w .negative))) (s : State w) :
    differential v (capCup w .negative s) = differential (fun t => v (capCup w .negative t)) s := by
  rw [capCup, differential_stabilize]
  have off : downFlag (stabilize w .negative (capCupData w s)) (lastIndex w .negative) = false := by
    rw [downFlag, stabilize_last_bit]
    rfl
  simp only [off, Bool.false_and, Bool.xor_false, old_capCup]
  rfl

theorem differential_positive_capCup (v : Vector (State (rightWord w .positive))) (s : State w) :
    differential v (capCup w .positive s) =
      (differential (fun t => v (capCup w .positive t)) s ^^ v (vertical w .positive s (s.color (0, n)))) := by
  rw [capCup, differential_stabilize]
  have on : downFlag (stabilize w .positive (capCupData w s)) (lastIndex w .positive) = true := by
    rw [downFlag, stabilize_last_bit, free_last]
    simp [capCupData, cupBit]
  have update : setState (stabilize w .positive (capCupData w s)) (lastIndex w .positive) false =
      vertical w .positive s (s.color (0, n)) := by
    rw [show false = cupBit .positive false from rfl, setState_last _ _ _ _ rfl]
    rfl
  simp only [on, update, Bool.true_and, old_capCup]
  rfl

theorem differential_negative_vertical (v : Vector (State (rightWord w .negative))) (s : State w) (b : Bool) :
    differential v (vertical w .negative s b) =
      (differential (fun t => v (vertical w .negative t b)) s ^^
        ((b == s.color (0, n)) && v (capCup w .negative s))) := by
  let d : Data w := ⟨s, b, false, fun eq => (Bool.false_ne_true eq).elim⟩
  change differential v (stabilize w .negative d) = _
  rw [differential_stabilize]
  have on : downFlag (stabilize w .negative d) (lastIndex w .negative) = (b == s.color (0, n)) := by
    rw [downFlag, stabilize_last_bit, free_last]
    rfl
  rw [on]
  by_cases same : b = s.color (0, n)
  · have update : setState (stabilize w .negative d) (lastIndex w .negative) false =
        capCup w .negative s := by
      rw [show false = cupBit .negative true from rfl, setState_last _ _ _ _ same]
      exact congrArg (stabilize w .negative) (data_ext _ _ rfl same rfl)
    rw [update]
    rfl
  · simp only [Bool.eq_false_iff.mpr (fun has => same (beq_iff_eq.mp has)), Bool.false_and, Bool.xor_false]
    rfl

/-- Read both vertical coordinates on each old state. -/
def traceVertical (sign : Sign) (v : Vector (State (rightWord w sign))) : Vector (State w) :=
  fun s => v (vertical w sign s false) ^^ v (vertical w sign s true)

/-- Copy the old coefficient to both vertical coordinates. -/
def extendVertical (sign : Sign) (v : Vector (State w)) : Vector (State (rightWord w sign)) :=
  fun t => let d := recover w sign t; !d.cup && v d.source

@[simp] theorem extendVertical_vertical (sign : Sign) (v : Vector (State w)) (s : State w) (b : Bool) :
    extendVertical w sign v (vertical w sign s b) = v s := by
  simp [extendVertical, vertical]

@[simp] theorem extendVertical_capCup (sign : Sign) (v : Vector (State w)) (s : State w) :
    extendVertical w sign v (capCup w sign s) = false := by
  simp [extendVertical, capCup, capCupData]

theorem traceVertical_positive_chain (v : Vector (State (rightWord w .positive))) :
    traceVertical w .positive (differential v) = differential (traceVertical w .positive v) := by
  funext s
  simp only [traceVertical, differential_positive_vertical]
  exact (congrFun ((complex w).map_add (fun t => v (vertical w .positive t false))
    (fun t => v (vertical w .positive t true))) s).symm

theorem extendVertical_negative_chain (v : Vector (State w)) :
    differential (extendVertical w .negative v) = extendVertical w .negative (differential v) := by
  funext t
  rcases state_cases w .negative t with ⟨s, b, rfl⟩ | ⟨s, rfl⟩
  · simp only [differential_negative_vertical, extendVertical_vertical, extendVertical_capCup, Bool.and_false,
      Bool.xor_false]
  · simp only [differential_negative_capCup, extendVertical_capCup]
    exact congrFun (complex w).map_zero s

private theorem extendVector_vertical (sign : Sign) (v : Vector (State w)) (s : State w) (b : Bool) :
    extendVector w sign v (vertical w sign s b) = ((b == !s.color (0, n)) && v s) := by
  simp [extendVector, recover_stabilize, selected, vertical]

private theorem extendVector_capCup (sign : Sign) (v : Vector (State w)) (s : State w) :
    extendVector w sign v (capCup w sign s) = false := by
  simp [extendVector, recover_stabilize, selected, capCup, capCupData]

private theorem restrictVector_vertical (sign : Sign) (v : Vector (State (rightWord w sign))) (s : State w) :
    restrictVector w sign v s = v (vertical w sign s (!s.color (0, n))) := rfl

@[simp] theorem traceVertical_extendVector (sign : Sign) (v : Vector (State w)) :
    traceVertical w sign (extendVector w sign v) = v := by
  funext s
  simp only [traceVertical, extendVector_vertical]
  cases s.color (0, n) <;> simp

@[simp] theorem restrictVector_extendVertical (sign : Sign) (v : Vector (State w)) :
    restrictVector w sign (extendVertical w sign v) = v := by
  funext s
  rw [restrictVector_vertical, extendVertical_vertical]

/-- The positive contraction reads the cap-cup coefficient on both vertical states. -/
def positiveHomotopy (v : Vector (State (rightWord w .positive))) : Vector (State (rightWord w .positive)) :=
  fun t => let d := recover w .positive t; !d.cup && v (capCup w .positive d.source)

/-- The negative contraction reads both vertical coefficients on the cap-cup state. -/
def negativeHomotopy (v : Vector (State (rightWord w .negative))) : Vector (State (rightWord w .negative)) :=
  fun t => let d := recover w .negative t; d.cup && traceVertical w .negative v d.source

@[simp] theorem positiveHomotopy_vertical (v : Vector (State (rightWord w .positive))) (s : State w) (b : Bool) :
    positiveHomotopy w v (vertical w .positive s b) = v (capCup w .positive s) := by
  simp [positiveHomotopy, vertical]

@[simp] theorem positiveHomotopy_capCup (v : Vector (State (rightWord w .positive))) (s : State w) :
    positiveHomotopy w v (capCup w .positive s) = false := by
  simp [positiveHomotopy, capCup, capCupData]

@[simp] theorem negativeHomotopy_vertical (v : Vector (State (rightWord w .negative))) (s : State w) (b : Bool) :
    negativeHomotopy w v (vertical w .negative s b) = false := by
  simp [negativeHomotopy, vertical]

@[simp] theorem negativeHomotopy_capCup (v : Vector (State (rightWord w .negative))) (s : State w) :
    negativeHomotopy w v (capCup w .negative s) = traceVertical w .negative v s := by
  simp [negativeHomotopy, capCup, capCupData]

theorem positiveHomotopy_identity (v : Vector (State (rightWord w .positive))) :
    add (differential (positiveHomotopy w v)) (positiveHomotopy w (differential v)) =
      add (extendVector w .positive (traceVertical w .positive v)) v := by
  funext t
  rcases state_cases w .positive t with ⟨s, b, rfl⟩ | ⟨s, rfl⟩
  · simp only [add, differential_positive_vertical, positiveHomotopy_vertical, differential_positive_capCup,
      extendVector_vertical, traceVertical]
    cases s.color (0, n) <;> cases b <;>
      simp [Bool.xor_left_comm, Bool.xor_comm]
  · simp only [add, differential_positive_capCup, positiveHomotopy_capCup, positiveHomotopy_vertical,
      extendVector_capCup, Bool.xor_false, Bool.false_xor]
    have off := congrFun (complex w).map_zero s
    change (differential (fun _ => false)) s = false at off
    rw [off, Bool.false_xor]

theorem negativeHomotopy_identity (v : Vector (State (rightWord w .negative))) :
    add (differential (negativeHomotopy w v)) (negativeHomotopy w (differential v)) =
      add (extendVertical w .negative (restrictVector w .negative v)) v := by
  funext t
  rcases state_cases w .negative t with ⟨s, b, rfl⟩ | ⟨s, rfl⟩
  · simp only [add, differential_negative_vertical, negativeHomotopy_vertical, negativeHomotopy_capCup,
      extendVertical_vertical, restrictVector_vertical, Bool.xor_false, traceVertical]
    have off := congrFun (complex w).map_zero s
    change (differential (fun _ => false)) s = false at off
    rw [off, Bool.false_xor]
    cases s.color (0, n) <;> cases b <;> simp [Bool.xor_comm]
  · simp only [add, differential_negative_capCup, negativeHomotopy_capCup, traceVertical,
      differential_negative_vertical, extendVertical_capCup, Bool.false_xor]
    have terms := congrFun ((complex w).map_add (fun t => v (vertical w .negative t false))
      (fun t => v (vertical w .negative t true))) s
    change differential (fun t => v (vertical w .negative t false) ^^ v (vertical w .negative t true)) s =
      (differential (fun t => v (vertical w .negative t false)) s ^^
        differential (fun t => v (vertical w .negative t true)) s) at terms
    rw [terms]
    cases s.color (0, n) <;> simp [Bool.xor_left_comm, Bool.xor_comm]

private theorem capCup_bits (sign : Sign) {s t : State w} (bits : s.bits = t.bits) :
    (capCup w sign s).bits = (capCup w sign t).bits := by
  funext k
  rcases newIndex_cases w sign k with rfl | ⟨i, rfl⟩
  · simp [capCup, capCupData]
  · simp [capCup, capCupData, bits]

private theorem capCup_source (sign : Sign) (s : State w) : (recover w sign (capCup w sign s)).source = s := by
  rw [capCup, recover_stabilize]
  rfl

private theorem coefficient_capCup (sign : Sign) {s t : State w} (bits : s.bits = t.bits) :
    coefficient (capCup w sign s).labels (capCup w sign t).labels = coefficient s.labels t.labels := by
  let baseRows := rows w t.bits
  let newRows := rows (rightWord w sign) (capCup w sign t).bits
  have oldValid : s.labels ∈ labelings (closedComponents baseRows) := by
    change s.labels ∈ labelings (closedComponents (rows w t.bits))
    rw [← bits]
    exact s.valid
  have newValid : (capCup w sign s).labels ∈ labelings (closedComponents newRows) := by
    change (capCup w sign s).labels ∈ labelings (closedComponents (rows _ (capCup w sign t).bits))
    rw [← capCup_bits w sign bits]
    exact (capCup w sign s).valid
  apply Bool.eq_iff_iff.mpr
  rw [BarNatanEdgeTensor.coefficient_eq_true_iff newRows newValid (capCup w sign t).valid,
    BarNatanEdgeTensor.coefficient_eq_true_iff baseRows oldValid t.valid]
  change (∀ x, changeBasis ((capCup w sign s).color x) ((capCup w sign t).color x) = true) ↔
    (∀ x, changeBasis (s.color x) (t.color x) = true)
  have color (u : State w) : (capCup w sign u).color = extendColor w u.color (u.color (0,n)) :=
    stabilize_color w sign _
  simp only [color]
  constructor
  · intro test x
    by_cases grid : x ∈ closedVertices n w.length
    · simpa only [extendColor_old w _ _ grid] using test x
    · rw [s.padding x grid, t.padding x grid]
      rfl
  · intro test x
    by_cases grid : x ∈ closedVertices (n+1) (w.length+1)
    · obtain ⟨row, col⟩ := mem_closedVertices.mp grid
      by_cases lastCol : x.2 = n+1
      · have atCol : x = (x.1,n+1) := Prod.ext rfl lastCol
        rw [atCol, extendColor_extra w _ _ row, extendColor_extra w _ _ row]
        exact test (0,n)
      · by_cases lastRow : x.1 = w.length+1
        · have atRow : x = (w.length+1,x.2) := Prod.ext lastRow rfl
          have beforeLast : x.2 ≤ n := by omega
          rw [atRow, extendColor_bottom w _ _ beforeLast, extendColor_bottom w _ _ beforeLast]
          exact test (0,x.2)
        · have oldGrid : x ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨by omega,by omega⟩
          simpa only [extendColor_old w _ _ oldGrid] using test x
    · simp [extendColor, grid, changeBasis]

private theorem capCup_fiber (sign : Sign) (s : State w) :
    (fiber (rightWord w sign) (capCup w sign s).bits).Perm ((fiber w s.bits).map (capCup w sign)) := by
  have nodup : ((fiber w s.bits).map (capCup w sign)).Nodup := by
    apply List.pairwise_map.mpr
    refine (fiber_nodup s.bits).imp (fun ne eq => ne ?_)
    simpa only [capCup_source] using congrArg (fun t => (recover w sign t).source) eq
  apply (List.perm_ext_iff_of_nodup (fiber_nodup _) nodup).mpr
  intro t
  rw [mem_fiber, List.mem_map]
  constructor
  · intro bits
    let d := recover w sign t
    have source : d.source.bits = s.bits := by
      funext i
      rw [recover_bits, bits]
      exact stabilize_old_bit w sign (capCupData w s) i
    have cup : d.cup = true := by
      rw [recover_cup, bits]
      change cupBit sign ((stabilize w sign (capCupData w s)).bits (lastIndex w sign)) = true
      rw [stabilize_last_bit, cupBit_twice]
      rfl
    have same : capCupData w d.source = d := data_ext _ _ rfl (d.admissible cup).symm cup.symm
    exact ⟨d.source, mem_fiber.mpr source,
      (congrArg (stabilize w sign) same).trans (stabilize_recover w sign t)⟩
  · rintro ⟨u, member, rfl⟩
    exact capCup_bits w sign (mem_fiber.mp member)

/-- In the cap-cup sector, the tensor change of basis is the old change
of basis on the identified circles. -/
theorem changeCube_capCup (sign : Sign) (v : Vector (State (rightWord w sign))) (s : State w) :
    changeCube v (capCup w sign s) = changeCube (fun t => v (capCup w sign t)) s := by
  rw [changeCube_eq_transform, changeCube_eq_transform, transform, transform,
    sum_perm (capCup_fiber w sign s), sum_map_eq]
  apply sum_congr
  intro t member
  exact congrArg (v (capCup w sign t) && ·) (coefficient_capCup w sign (mem_fiber.mp member))

/-- In the vertical sector, the change of basis separates the old labels
from the final free label. -/
theorem changeCube_vertical (sign : Sign) (v : Vector (State (rightWord w sign))) (s : State w) (b : Bool) :
    changeCube v (vertical w sign s b) =
      (changeCube (fun t => v (vertical w sign t false)) s ^^
        (b && changeCube (fun t => v (vertical w sign t true)) s)) := by
  rw [changeCube_eq_transform, changeCube_eq_transform, changeCube_eq_transform, transform, transform, transform,
    sum_vertical_fiber, ← Linearization.sum_and_left, ← sum_xor]
  apply sum_congr
  intro t member
  change (v (vertical w sign t false) && coefficient (vertical w sign t false).labels (vertical w sign s b).labels ^^
      v (vertical w sign t true) && coefficient (vertical w sign t true).labels (vertical w sign s b).labels) =
    (v (vertical w sign t false) && coefficient t.labels s.labels ^^
      b && (v (vertical w sign t true) && coefficient t.labels s.labels))
  rw [coefficient_vertical sign (mem_fiber.mp member), coefficient_vertical sign (mem_fiber.mp member)]
  simp [changeBasis, Bool.and_assoc, Bool.and_comm]

end Jones.Khovanov.StabilizationColors
