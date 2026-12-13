import Proofs.FiveStrandPrimePowerTwists

/-!
# Growth rates allowed by the two five-strand Wronskian estimates

All orders are multiplied by 60, which clears denominators through five.
At every strict gap the sum of orders up to the gap is integral in the
original scale. The mean is fixed by the determinant of the base braid.

The analytic estimates are explicit hypotheses in this module.
-/

namespace Jones.TL₅.Wronskian

/-- Sorted orders of the four-dimensional block, in sixtieths. -/
structure Four (w : Int) where
  a : Int
  b : Int
  c : Int
  d : Int
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d
  det : a+b+c+d = 60*w
  cut1 : a < b → 60 ∣ a
  cut2 : b < c → 60 ∣ a+b
  cut3 : c < d → 60 ∣ a+b+c

/-- Sorted orders of the five-dimensional block, in sixtieths. -/
structure Five (w : Int) where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d
  de : d ≤ e
  det : a+b+c+d+e = 120*w
  cut1 : a < b → 60 ∣ a
  cut2 : b < c → 60 ∣ a+b
  cut3 : c < d → 60 ∣ a+b+c
  cut4 : d < e → 60 ∣ a+b+c+d

variable {w : Int} (p : Four w) (q : Five w)

def Four.spread := p.d - p.a
def Five.spread := q.e - q.a
def Four.cost := 3*p.spread + (p.c-p.b)
def Five.cost := 4*q.spread + 2*(q.d-q.b)

theorem Four.bounds : 0 ≤ p.spread ∧ p.cost ≤ 4*p.spread := by
  have := p.ab
  have := p.bc
  have := p.cd
  unfold Four.cost Four.spread
  omega

theorem Five.bounds : 0 ≤ q.spread ∧ q.cost ≤ 6*q.spread := by
  have := q.ab
  have := q.bc
  have := q.cd
  have := q.de
  unfold Five.cost Five.spread
  omega

theorem Four.gap (ev : w % 2 = 0) (pos : 0 < p.spread) :
    40 ≤ p.spread ∧
    (4*p.spread-p.cost < 40 → p.a=p.b ∧ p.c=p.d ∧ 60 ∣ p.spread) := by
  have := p.ab
  have := p.bc
  have := p.cd
  have := p.cut1
  have := p.cut2
  have := p.cut3
  have := p.det
  unfold Four.cost Four.spread at *
  by_cases x : p.a=p.b <;> by_cases y : p.b=p.c <;> by_cases z : p.c=p.d <;> omega

theorem Five.gap (pos : 40 ≤ q.spread)
    (loss : 6*q.spread-q.cost < 40) :
    q.a=q.b ∧ q.d=q.e ∧ 10 ∣ q.spread := by
  have := q.ab
  have := q.bc
  have := q.cd
  have := q.de
  have := q.cut1
  have := q.cut2
  have := q.cut3
  have := q.cut4
  have := q.det
  unfold Five.cost Five.spread at *
  by_cases x : q.a=q.b <;> by_cases y : q.b=q.c <;>
    by_cases z : q.c=q.d <;> by_cases t : q.d=q.e <;> omega

theorem Five.midpoint (pos : 40 ≤ q.spread)
    (lo : q.a=q.b) (hi : q.d=q.e) (gap : 60 ∣ q.spread) (nz : ¬ 5 ∣ w) :
    q.a+q.e ≤ 48*w-12 ∨ 48*w+12 ≤ q.a+q.e := by
  have := q.bc
  have := q.cd
  have := q.cut2
  have := q.cut3
  have := q.det
  unfold Five.spread at *
  by_cases y : q.b=q.c <;> by_cases z : q.c=q.d <;> omega

/-- Inequalities from the paper proof. The first is for the five-term
relation when the packet on the left cancels separately. The other
alternative is rank at most eight or rank nine on all ten terms.
The shifts ±96 allow either sign of the total writhe. -/
structure Estimate (n : Int) : Prop where
  separate : p.spread = 0 → n*q.spread ≤ 5*q.cost
  joint :
    let S := max p.spread q.spread
    let G := p.cost + q.cost
    n*S ≤ 13*G+600 ∨
    (n*S ≤ 15*G+600 ∧
     n*(q.e-p.a-9*w) ≤ 15*G+696 ∧
     n*(p.d-q.a+9*w) ≤ 15*G+696)

private theorem full_rank {n : Int} (large : 150 < n)
    (ev : w % 2 = 0) (nz : ¬ 5 ∣ w) (pos : 0 < p.spread)
    (h : Estimate p q n) : False := by
  let S := max p.spread q.spread
  let G := p.cost + q.cost
  have ps : p.spread ≤ S := Int.le_max_left ..
  have qs : q.spread ≤ S := Int.le_max_right ..
  have forty := (p.gap ev pos).1
  have pb := p.bounds.2
  have qb := q.bounds.2
  have gb : G ≤ 10*S := by unfold G; omega
  have strict := Int.mul_lt_mul_of_pos_right large (show 0 < S by omega)
  have joint : n*S ≤ 13*G+600 ∨
      (n*S ≤ 15*G+600 ∧ n*(q.e-p.a-9*w) ≤ 15*G+696 ∧
        n*(p.d-q.a+9*w) ≤ 15*G+696) := h.joint
  rcases joint with small|⟨lim,up,down⟩
  · omega
  have loss : 10*S - (p.cost+q.cost) < 40 := by change 10*S-G < 40; omega
  obtain ⟨pa,pd,dvp⟩ := (p.gap ev pos).2 (by omega)
  have q40 : 40 ≤ q.spread := by omega
  obtain ⟨qa,qe,dvq⟩ := q.gap q40 (by omega)
  have same : p.spread = q.spread := by omega
  have sp : S = p.spread := by simp [S,same]
  have mid := q.midpoint q40 qa qe (by omega) nz
  have center : p.a+p.d = 30*w := by have := p.det; omega
  have either : S+6 ≤ q.e-p.a-9*w ∨ S+6 ≤ p.d-q.a+9*w := by
    simp only [Four.spread, Five.spread] at sp same
    omega
  rcases either with hi|lo
  · have := Int.mul_le_mul_of_nonneg_right (show 151 ≤ n by omega) (show 0 ≤ q.e-p.a-9*w by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show 151 ≤ n by omega) (show 0 ≤ p.d-q.a+9*w by omega)
    omega

theorem no_spread {n : Int} (large : 150 < n)
    (ev : w % 2 = 0) (nz : ¬ 5 ∣ w) (h : Estimate p q n) :
    p.spread = 0 ∧ q.spread = 0 := by
  have p0 : p.spread = 0 := by
    have := p.bounds.1
    by_cases hp : 0 < p.spread
    · exact (full_rank p q large ev nz hp h).elim
    omega
  have lim := h.separate p0
  have := q.bounds.1
  have := q.bounds.2
  have := Int.mul_le_mul_of_nonneg_right (show 151 ≤ n by omega) q.bounds.1
  exact ⟨p0,by omega⟩

/-- The arithmetic obstruction starting from the actual knot and coefficient
hypotheses and the two spectral profiles satisfying the analytic estimates. -/
theorem unitJones_no_spread (b : BraidWord 4) (m : Int) (n : Nat) (large : 150 < n)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n b).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n b).flatten m⟩ =
      oneCoefficient)
    (u : Four (writhe b)) (v : Five (writhe b)) (est : Estimate u v n) :
    u.spread = 0 ∧ v.spread = 0 := by
  have power := (fullTwistInsertion_isKnot_iff _ _).mp knot
  have ev := writhe_even_of_knot b (ClosurePermutation.isKnot_of_power b n power)
  refine no_spread u v (by omega) ev ?_ est
  have total := powerExponent_dvd_thirtySix_or_writhe_abs_four_of_unitJones_fullTwisted_power
    b m n (by omega) knot unit
  rcases total with small|four
  · have := Nat.le_of_dvd (by decide : 0 < 36) small
    omega
  rw [writhe_fullTwistInsertion, Int.natAbs_eq_iff] at four
  have count : ∀ k : Nat, writhe (List.replicate k b).flatten = (k : Int) * writhe b := by
    intro k
    induction k with
    | zero => simp [writhe]
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,show ∀ l : BraidWord 4,
        writhe (b++l) = writhe b+writhe l by simp [writhe],ih,Int.natCast_succ,
        Int.add_mul,Int.one_mul,Int.add_comm]
  rw [count] at four
  intro dvd
  have : 5 ∣ (n : Int) * writhe b := Int.dvd_mul_of_dvd_right dvd
  omega

end Jones.TL₅.Wronskian
