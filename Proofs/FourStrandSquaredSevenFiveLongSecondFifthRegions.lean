import Proofs.AffineLaurent
import Proofs.FourStrandSquaredSevenFiveLongSecondFifthEdges

/-! Affine regions for the second-fifth configuration. -/

namespace Jones.TL₄.FoldKernelTransfer.SecondFifth

open AffineLaurent

def shift (s z : Int) : Int := if s=1 then z else z-1

private def lowerRay (lo : Int) : Exponent := ⟨-1,0,lo⟩
private def upperRay (hi : Int) : Exponent := ⟨1,0,hi⟩

private def axes (lo hi : Int) (right : Bool) (admissible : Int → Bool) : List Exponent :=
  lowerRay lo :: (if right then [upperRay hi] else []) ++
    ((List.range 19).map fun n => Int.ofNat n-9).filterMap fun n =>
      if lo < n && n < hi && admissible n then some (Exponent.fixed n) else none

private theorem axes_cover (lo hi n : Int) (right : Bool) (admissible : Int → Bool)
    (loBound : -9 ≤ lo) (hiBound : hi ≤ 9) (canUseUpper : hi ≤ n → right = true)
    (valid : admissible n = true) :
    ∃ axis ∈ axes lo hi right admissible, ∃ x : Int, 0 ≤ x ∧ ∀ y, axis.degree x y=n := by
  by_cases left : n ≤ lo
  · refine ⟨lowerRay lo,by simp [axes],lo-n,by omega,?_⟩
    intro y
    simp [lowerRay,Exponent.degree]
    omega
  by_cases hr : hi ≤ n
  · have useUpper := canUseUpper hr
    refine ⟨upperRay hi,by simp [axes,useUpper],n-hi,by omega,?_⟩
    intro y
    simp [upperRay,Exponent.degree]
  let i := (n+9).toNat
  have iRange : i < 19 := by dsimp [i]; omega
  have iValue : Int.ofNat i-9=n := by dsimp [i]; omega
  refine ⟨.fixed n,?_ ,0,by omega,by simp⟩
  unfold axes
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  refine ⟨n,List.mem_map.mpr ⟨i,List.mem_range.mpr iRange,iValue⟩,?_⟩
  simp [show lo < n by omega,show n < hi by omega,valid]

/-- The nonzero prefix cases after orienting by reflection. -/
def prefixes (e : Int) : List Int := [-3,-2,if e=1 then 1 else -1]

theorem prefix_mem (p e : Int) (short : e=1 ∨ e= -1) (central : -3 ≤ p ∧ p ≤ 1)
    (nonzero : p ≠ 0) (prefixNonzero : p+e ≠ 0) : p ∈ prefixes e := by
  rcases short with rfl | rfl <;> simp [prefixes] <;> omega

private def restricted (p e : Int) (positiveFourth : Bool) : Bool :=
  positiveFourth && (e == -1) && p ≤ -2

private def allowUpper (z p e : Int) (positiveFourth : Bool) : Bool :=
  !restricted p e positiveFourth || (p == -2 && z == 1)

private def admissible (s z p e : Int) (positiveFourth : Bool) (t : Int) : Bool :=
  (t ≤ -2 || 1 ≤ t) && (1+t-p-e+shift s z ≤ -3 || 3 ≤ 1+t-p-e+shift s z) &&
    (!restricted p e positiveFourth || t ≤ 0 || (p == -2 && z == 1 && 4 ≤ t))

/-- The two rays and the admissible points between them. The constrained
positive tail isolates the value four from the ray starting at five. -/
def regionAxes (s z p e : Int) (positiveFourth : Bool) : List Exponent :=
  let lo := min (-2) (p+e-shift s z-4)
  let hi := if restricted p e positiveFourth then 5 else max 1 (p+e-shift s z+2)
  axes lo hi (allowUpper z p e positiveFourth) (admissible s z p e positiveFourth)

private theorem shift_bounds (s z : Int) (diff : z=0 ∨ z=1) :
    -1 ≤ shift s z ∧ shift s z ≤ 1 := by
  unfold shift
  split <;> omega

/-- Cover the allowed values of the fourth-plus-sixth sum. -/
theorem regionAxes_cover (s z p e t : Int) (positiveFourth : Bool)
    (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1) (central : -3 ≤ p ∧ p ≤ 1)
    (sumCases : t ≤ -2 ∨ 1 ≤ t)
    (lastLong : 1+t-p-e+shift s z ≤ -3 ∨ 3 ≤ 1+t-p-e+shift s z)
    (oriented : positiveFourth=true → e= -1 → p ≤ -2 → 1 ≤ t → p= -2 ∧ z=1 ∧ 4 ≤ t) :
    ∃ axis ∈ regionAxes s z p e positiveFourth, ∃ x : Int, 0 ≤ x ∧ ∀ y, axis.degree x y=t := by
  let lo := min (-2) (p+e-shift s z-4)
  let hi := if restricted p e positiveFourth then 5 else max 1 (p+e-shift s z+2)
  have shiftBounds := shift_bounds s z diff
  have loBound : -9 ≤ lo := by dsimp [lo]; omega
  have hiBound : hi ≤ 9 := by dsimp [hi]; split <;> omega
  have orientation (use : restricted p e positiveFourth = true) (high : 1 ≤ t) :
      p= -2 ∧ z=1 ∧ 4 ≤ t := by
    simp only [restricted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at use
    exact oriented use.1.1 use.1.2 use.2 high
  have upper : hi ≤ t → allowUpper z p e positiveFourth=true := by
    intro ht
    cases use : restricted p e positiveFourth
    · simp [allowUpper,use]
    · have h : hi=5 := by simp [hi,use]
      rw [h] at ht
      obtain ⟨hp,hz,_⟩ := orientation use (by omega)
      simp [allowUpper,hp,hz]
  have first : ((t ≤ -2 || 1 ≤ t) : Bool)=true := by simpa using sumCases
  have last : ((1+t-p-e+shift s z ≤ -3 || 3 ≤ 1+t-p-e+shift s z) : Bool)=true := by
    simpa using lastLong
  have valid : admissible s z p e positiveFourth t=true := by
    simp only [admissible,first,last,Bool.true_and]
    cases use : restricted p e positiveFourth
    · simp
    · by_cases negative : t ≤ 0
      · simp [negative]
      · obtain ⟨hp,hz,large⟩ := orientation use (by omega)
        simp [hp,hz,large]
  exact axes_cover lo hi t _ _ loBound hiBound upper valid

/-- The four alternative affine bounds on the fourth exponent. -/
def fourthEdges (p e : Int) (axis : Exponent) (positiveFourth : Bool) : List Exponent :=
  let base := Exponent.fixed (if positiveFourth then 3 else -3)
  let edge := axis.scale (e*(p+e))+base
  [base,axis+base,edge,edge+.fixed (e*p)]

private def dominates (positiveFourth : Bool) (a b : Exponent) : Bool :=
  if positiveFourth then b.first ≤ a.first && b.constant ≤ a.constant
  else a.first ≤ b.first && a.constant ≤ b.constant

/-- Choose the bound that is strongest throughout this region. -/
def selectEdge (p e : Int) (axis : Exponent) (positiveFourth : Bool) : Option Exponent :=
  let choices := fourthEdges p e axis positiveFourth
  choices.find? fun a => choices.all (dominates positiveFourth a)

def withSlack (positiveFourth : Bool) (edge : Exponent) : Exponent :=
  edge+(⟨0,if positiveFourth then 1 else -1,0⟩ : Exponent)

private theorem axes_second_zero (lo hi : Int) (right : Bool) (admissible : Int → Bool)
    (axis : Exponent) (mem : axis ∈ axes lo hi right admissible) : axis.second=0 := by
  unfold axes at mem
  rcases List.mem_cons.mp mem with rfl | rest
  · rfl
  rcases List.mem_append.mp rest with tail | point
  · cases right <;> simp [upperRay] at tail
    subst axis
    rfl
  · obtain ⟨n,_,piece⟩ := List.mem_filterMap.mp point
    split at piece
    · cases piece
      rfl
    · contradiction

private theorem fourth_cover (p e : Int) (axis : Exponent) (axisZero : axis.second=0)
    (positiveFourth : Bool) (edge : Exponent)
    (mem : edge ∈ fourthEdges p e axis positiveFourth) (x d : Int)
    (bound : if positiveFourth then edge.degree x 0 ≤ d else d ≤ edge.degree x 0) :
    ∃ y : Int, 0 ≤ y ∧ (withSlack positiveFourth edge).degree x y=d := by
  have addSecond (a b : Exponent) : (a+b).second=a.second+b.second := rfl
  have second : edge.second=0 := by
    simp only [fourthEdges,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [Exponent.fixed,Exponent.scale,axisZero,addSecond]
  cases positiveFourth
  · have below : d ≤ edge.degree x 0 := bound
    refine ⟨edge.degree x 0-d,by omega,?_⟩
    rw [withSlack,degree_add]
    simp [Exponent.degree,second]
    omega
  · have above : edge.degree x 0 ≤ d := bound
    refine ⟨d-edge.degree x 0,by omega,?_⟩
    rw [withSlack,degree_add]
    simp [Exponent.degree,second]
    omega

private def edgesExist (s z e : Int) : Bool :=
  (prefixes e).all fun p => [true,false].all fun pos =>
    (regionAxes s z p e pos).all fun axis => (selectEdge p e axis pos).isSome

set_option maxRecDepth 8192 in
private theorem edgesExist_checked (s z e : Int) (sign : s=1 ∨ s= -1)
    (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1) : edgesExist s z e = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;>
    rcases short with rfl | rfl <;> decide +kernel

/-- The bound on a fourth run allows an independent nonnegative slack. -/
theorem region_cover (s z p e d t : Int) (positiveFourth : Bool)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1)
    (central : -3 ≤ p ∧ p ≤ 1) (pmem : p ∈ prefixes e)
    (sumCases : t ≤ -2 ∨ 1 ≤ t)
    (lastLong : 1+t-p-e+shift s z ≤ -3 ∨ 3 ≤ 1+t-p-e+shift s z)
    (oriented : positiveFourth=true → e= -1 → p ≤ -2 → 1 ≤ t → p= -2 ∧ z=1 ∧ 4 ≤ t)
    (bounds : if positiveFourth then
      3 ≤ d ∧ t+3 ≤ d ∧ e*(p+e)*t+3 ≤ d ∧ e*(p+e)*t+e*p+3 ≤ d
      else d ≤ -3 ∧ d ≤ t-3 ∧ d ≤ e*(p+e)*t-3 ∧ d ≤ e*(p+e)*t+e*p-3) :
    ∃ axis ∈ regionAxes s z p e positiveFourth, ∃ edge : Exponent,
      selectEdge p e axis positiveFourth=some edge ∧
      ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y ∧
        (withSlack positiveFourth edge).degree x y=d ∧ axis.degree x y=t := by
  obtain ⟨axis,amem,x,nx,tValue⟩ :=
    regionAxes_cover s z p e t positiveFourth diff short central sumCases lastLong oriented
  have edgeExists := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (edgesExist_checked s z e sign diff short) p pmem) positiveFourth (by cases positiveFourth <;> simp))
      axis amem
  obtain ⟨edge,hit⟩ := Option.isSome_iff_exists.mp edgeExists
  have edgeMem : edge ∈ fourthEdges p e axis positiveFourth := by
    unfold selectEdge at hit
    exact List.mem_of_find?_eq_some hit
  have axisZero : axis.second=0 := by
    unfold regionAxes at amem
    exact axes_second_zero _ _ _ _ _ amem
  have edgeBound : if positiveFourth then edge.degree x 0 ≤ d else d ≤ edge.degree x 0 := by
    cases positiveFourth <;>
      simp only [fourthEdges,List.mem_cons,List.mem_nil_iff,or_false] at edgeMem <;>
      rcases edgeMem with rfl | rfl | rfl | rfl <;>
      simp [degree_fixed,degree_add,degree_scale,tValue] at bounds ⊢ <;> omega
  obtain ⟨y,ny,dVal⟩ := fourth_cover p e axis axisZero positiveFourth edge edgeMem x d edgeBound
  exact ⟨axis,amem,edge,hit,x,y,nx,ny,dVal,tValue y⟩

end Jones.TL₄.FoldKernelTransfer.SecondFifth
