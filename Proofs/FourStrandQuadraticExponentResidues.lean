import Proofs.FourStrandSquaredSixRunArithmetic

/-!
# Finite checks for polynomial run exponents

A parameter on an integer line or parabola can range over an unbounded
interval. A bounded set of representatives preserves divisibility,
the signed exponent residues, and the capped exponents that determine
the tested trace bands.
-/

namespace Jones.TL₄.FoldKernelTransfer

/-- A quadratic numerator for a signed run exponent. -/
structure ExponentQuadratic where
  quadratic : Int
  linear : Int
  constant : Int
  deriving Repr

namespace ExponentQuadratic

/-- Evaluate the numerator at an integer parameter. -/
def eval (p : ExponentQuadratic) (x : Int) : Int := (p.quadratic*x+p.linear)*x+p.constant

/-- The constant numerator. -/
def const (c : Int) : ExponentQuadratic := ⟨0,0,c⟩

/-- The parameter with coefficient `a`. -/
def linearTerm (a : Int) : ExponentQuadratic := ⟨0,a,0⟩

/-- Add numerators with the same denominator. -/
def add (p q : ExponentQuadratic) : ExponentQuadratic :=
  ⟨p.quadratic+q.quadratic,p.linear+q.linear,p.constant+q.constant⟩

/-- Multiply the numerator by an integer. -/
def scale (a : Int) (p : ExponentQuadratic) : ExponentQuadratic :=
  ⟨a*p.quadratic,a*p.linear,a*p.constant⟩

@[simp] theorem eval_const (c t : Int) : (const c).eval t = c := by simp [const,eval]
@[simp] theorem eval_linearTerm (a t : Int) : (linearTerm a).eval t = a*t := by simp [linearTerm,eval]
@[simp] theorem eval_add (p q : ExponentQuadratic) (t : Int) :
    (p.add q).eval t = p.eval t+q.eval t := by unfold add eval; grind only
@[simp] theorem eval_scale (a : Int) (p : ExponentQuadratic) (t : Int) :
    (p.scale a).eval t = a*(p.eval t) := by unfold scale eval; grind only

/-- At this distance from zero, a nonconstant numerator has fixed
sign on each ray and reaches the cap of three after division by `d`. -/
def tailBound (p : ExponentQuadratic) (d : Int) : Int :=
  if p.quadratic=0 ∧ p.linear=0 then 0 else (p.linear.natAbs:Int)+p.constant.natAbs+3*d+1

private def negate (p : ExponentQuadratic) : ExponentQuadratic :=
  ⟨-p.quadratic,-p.linear,-p.constant⟩

private def reflect (p : ExponentQuadratic) : ExponentQuadratic :=
  ⟨p.quadratic,-p.linear,p.constant⟩

private theorem negate_eval (p : ExponentQuadratic) (x : Int) : p.negate.eval x = -p.eval x := by
  simp [negate,eval] <;> grind only

private theorem reflect_eval (p : ExponentQuadratic) (x : Int) : p.reflect.eval (-x) = p.eval x := by
  simp [reflect,eval] <;> grind only

private theorem negate_bound (p : ExponentQuadratic) (d : Int) : p.negate.tailBound d=p.tailBound d := by
  simp [negate,tailBound]

private theorem reflect_bound (p : ExponentQuadratic) (d : Int) : p.reflect.tailBound d=p.tailBound d := by
  simp [reflect,tailBound]

private theorem above_cap (p : ExponentQuadratic) {d x : Int} (hd : 0 < d)
    (far : p.tailBound d ≤ x) (positive : 0 < p.quadratic ∨ p.quadratic=0 ∧ 0 < p.linear) :
    3*d ≤ p.eval x := by
  have nc : ¬(p.quadratic=0 ∧ p.linear=0) := by omega
  simp only [tailBound,nc,ite_false] at far
  have absB : -(p.linear.natAbs:Int) ≤ p.linear := by omega
  have absC : -(p.constant.natAbs:Int) ≤ p.constant := by omega
  have hx : 0 ≤ x := by omega
  have margin : 3*d ≤ x-(p.constant.natAbs:Int) := by omega
  have sumC : 0 ≤ p.constant+p.constant.natAbs := by omega
  rcases positive with aq | ⟨aq,bl⟩
  · have quadratic := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ p.quadratic-1) hx) hx
    have linear := Int.mul_nonneg (by omega : 0 ≤ p.linear+p.linear.natAbs) hx
    have gap := Int.mul_nonneg (by omega : 0 ≤ x-p.linear.natAbs-1) hx
    have expansion : p.eval x = x-(p.constant.natAbs:Int) +
        (p.quadratic-1)*x*x+(x-p.linear.natAbs-1)*x+(p.linear+p.linear.natAbs)*x+
          (p.constant+p.constant.natAbs) := by
      unfold eval
      grind only
    rw [expansion]
    omega
  · have linear := Int.mul_nonneg (by omega : 0 ≤ p.linear-1) hx
    have expansion : p.eval x = x-(p.constant.natAbs:Int)+(p.linear-1)*x+(p.constant+p.constant.natAbs) := by
      unfold eval
      rw [aq]
      grind only
    rw [expansion]
    omega

private theorem cap_high {d v : Int} (hd : 0 < d) (h : 3*d ≤ v) :
    capSquaredExponent 3 (v/d) = 3 := by
  have bound : 3 ≤ v/d := Int.le_ediv_of_mul_le hd h
  change max (-3) (min (v/d) 3) = 3
  rw [Int.min_eq_right bound]
  decide

private theorem cap_low {d v : Int} (hd : 0 < d) (h : v ≤ (-3)*d) :
    capSquaredExponent 3 (v/d) = -3 := by
  have bound : v/d ≤ -3 := Int.ediv_le_of_le_mul hd h
  change max (-3) (min (v/d) 3) = -3
  rw [Int.min_eq_left (by omega : v/d ≤ 3),Int.max_eq_left bound]

private theorem cap_agrees_positive (p : ExponentQuadratic) {d x y : Int} (hd : 0 < d)
    (hx : p.tailBound d ≤ x) (hy : p.tailBound d ≤ y) :
    capSquaredExponent 3 (p.eval x/d) = capSquaredExponent 3 (p.eval y/d) := by
  by_cases constant : p.quadratic=0 ∧ p.linear=0
  · simp [eval,constant.1,constant.2]
  · by_cases positive : 0 < p.quadratic ∨ p.quadratic=0 ∧ 0 < p.linear
    · rw [cap_high hd (p.above_cap hd hx positive),cap_high hd (p.above_cap hd hy positive)]
    · have hp : 0 < p.negate.quadratic ∨ p.negate.quadratic=0 ∧ 0 < p.negate.linear := by
        simp [negate]
        omega
      have bx : p.negate.tailBound d ≤ x := by rwa [negate_bound]
      have by' : p.negate.tailBound d ≤ y := by rwa [negate_bound]
      have negX := p.negate.above_cap hd bx hp
      have negY := p.negate.above_cap hd by' hp
      rw [negate_eval] at negX negY
      have xlow : p.eval x ≤ (-3)*d := by omega
      have ylow : p.eval y ≤ (-3)*d := by omega
      rw [cap_low hd xlow,cap_low hd ylow]

private theorem cap_agrees_negative (p : ExponentQuadratic) {d x y : Int} (hd : 0 < d)
    (hx : x ≤ -p.tailBound d) (hy : y ≤ -p.tailBound d) :
    capSquaredExponent 3 (p.eval x/d) = capSquaredExponent 3 (p.eval y/d) := by
  have bx : p.reflect.tailBound d ≤ -x := by rw [reflect_bound]; omega
  have by' : p.reflect.tailBound d ≤ -y := by rw [reflect_bound]; omega
  simpa only [reflect_eval] using p.reflect.cap_agrees_positive hd bx by'

private theorem eval_residue (p : ExponentQuadratic) {x y m : Int} (h : x%m=y%m) :
    p.eval x%m=p.eval y%m := by
  have diff : m ∣ x-y := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  have factor : p.eval x-p.eval y=(x-y)*(p.quadratic*(x+y)+p.linear) := by
    unfold eval
    grind only
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [factor]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left diff)

private theorem quotient_residue {x y d : Int} (hd : 0 < d) (h : x%(16*d)=y%(16*d)) :
    x%d=y%d ∧ (x/d)%16=(y/d)%16 := by
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  have hx : x=y+(k*16)*d := by grind only
  constructor
  · rw [hx,Int.add_mul_emod_self_right]
  · rw [hx,Int.add_mul_ediv_right _ _ (by omega : d≠0),Int.add_mul_emod_self_right]

/-- A common boundary beyond which all capped exponents are stable along
either ray. -/
def radius (ps : List ExponentQuadratic) (d : Int) : Int :=
  ps.foldr (fun p B => max (p.tailBound d) B) 0

private theorem tailBound_le_radius {ps : List ExponentQuadratic} {p : ExponentQuadratic}
    (mem : p ∈ ps) (d : Int) : p.tailBound d ≤ radius ps d := by
  induction ps with
  | nil => simp at mem
  | cons q qs ih =>
    rw [radius,List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Int.le_max_left _ _
    · exact Int.le_trans (ih tail) (Int.le_max_right _ _)

private theorem radius_nonneg (ps : List ExponentQuadratic) (d : Int) : 0 ≤ radius ps d := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p ps ih => exact Int.le_trans ih (Int.le_max_right _ _)

/-- Every parameter has a bounded representative preserving integrality,
the exponent residues modulo sixteen, and the capped exponents. -/
theorem exists_bounded_parameter (ps : List ExponentQuadratic) (d x : Int) (hd : 0 < d) :
    let B := radius ps d
    ∃ y, -(B+16*d) ≤ y ∧ y ≤ B+16*d ∧ x%(16*d)=y%(16*d) ∧
      ∀ p ∈ ps, p.eval x%d=p.eval y%d ∧ (p.eval x/d)%16=(p.eval y/d)%16 ∧
        capSquaredExponent 3 (p.eval x/d)=capSquaredExponent 3 (p.eval y/d) := by
  let B := radius ps d
  let m := 16*d
  have hm : 0 < m := by dsimp [m]; omega
  have hB : 0 ≤ B := radius_nonneg _ _
  by_cases upper : B < x
  · let y := B+(x-B)%m
    have nonneg := Int.emod_nonneg (x-B) (Int.ne_of_gt hm)
    have rem := Int.emod_lt_of_pos (x-B) hm
    have hy : B ≤ y := by dsimp [y]; omega
    have same : x%m=y%m := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      refine ⟨(x-B)/m,?_⟩
      have eq := Int.emod_add_mul_ediv (x-B) m
      dsimp [y]
      omega
    refine ⟨y,by dsimp [y,m] at *; omega,by dsimp [y,m] at *; omega,same,?_⟩
    intro p mem
    have h := tailBound_le_radius mem d
    exact ⟨(quotient_residue hd (p.eval_residue same)).1,(quotient_residue hd (p.eval_residue same)).2,
      p.cap_agrees_positive hd (by omega) (by omega)⟩
  · by_cases lower : x < -B
    · let y := -B-(-B-x)%m
      have nonneg := Int.emod_nonneg (-B-x) (Int.ne_of_gt hm)
      have rem := Int.emod_lt_of_pos (-B-x) hm
      have hy : y ≤ -B := by dsimp [y]; omega
      have same : x%m=y%m := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        refine ⟨-((-B-x)/m),?_⟩
        have eq := Int.emod_add_mul_ediv (-B-x) m
        dsimp [y]
        rw [Int.mul_neg]
        omega
      refine ⟨y,by dsimp [y,m] at *; omega,by dsimp [y,m] at *; omega,same,?_⟩
      intro p mem
      have h := tailBound_le_radius mem d
      exact ⟨(quotient_residue hd (p.eval_residue same)).1,(quotient_residue hd (p.eval_residue same)).2,
        p.cap_agrees_negative hd (by omega) (by omega)⟩
    · exact ⟨x,by omega,by omega,rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

end ExponentQuadratic
end Jones.TL₄.FoldKernelTransfer
