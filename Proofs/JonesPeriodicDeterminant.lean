import Init.Grind

/-!
# Integral trace obstruction for cyclic lifts cut in three points

Use x for the scalar block evaluated at minus one. The determinant of
the other block is x² by the doubled-tangle calculation. A unit value
on the p-fold lift gives the trace equation below, while the annular
congruence gives p ∣ x. The proof needs only p ≥ 2 and a quadratic jet.
-/

namespace Jones.Periodic

def tr (x y : Int) : Nat → Int
  | 0 => 2
  | 1 => y
  | n+2 => y * tr x y (n+1) - x*x * tr x y n

private theorem factor (x y : Int) (n : Nat) :
    y-2*x ∣ tr x y n - 2*x^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [tr]
    | 1 => simp [tr,Int.pow_succ]
    | k+2 =>
      obtain ⟨u,hu⟩ := ih (k+1) (by omega)
      obtain ⟨v,hv⟩ := ih k (by omega)
      refine ⟨y*u-x*x*v+2*x^(k+1),?_⟩
      rw [tr,Int.pow_succ]
      simp only [Int.pow_succ] at hu ⊢
      grind only

private theorem sign_of_unit {x : Int} (h : x ∣ 1) : x = 1 ∨ x = -1 := by
  by_cases a : 0 ≤ x
  · exact .inl (Int.eq_one_of_dvd_one a h)
  · have := Int.eq_one_of_dvd_one (a := -x) (by omega) (Int.neg_dvd.mpr h)
    omega

private theorem trace_neg (x y : Int) (n : Nat) :
    tr (-x) (-y) n = (-1)^n * tr x y n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [tr]
    | k+2 =>
      rw [tr,ih (k+1) (by omega),ih k (by omega),tr.eq_3 x y k]
      simp only [Int.pow_succ]
      grind only

private theorem jet (x : Int) (n : Nat) :
    ∃ r : Int, tr x (1+2*x) (n+2) =
      1+2*(n+2:Int)*x+(n+2:Int)*(2*(n+2:Int)-3)*x*x+x^3*r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0,by simp [tr]; grind only⟩
    | 1 => exact ⟨2,by simp [tr]; grind only⟩
    | k+2 =>
      obtain ⟨a,ha⟩ := ih (k+1) (by omega)
      obtain ⟨b,hb⟩ := ih k (by omega)
      let m := (k:Int)+2
      refine ⟨(1+2*x)*a - x*x*b + 2*(m+1)*(2*(m+1)-3) - 2*m - x*m*(2*m-3),?_⟩
      rw [tr.eq_3 _ _ (k+2),ha,hb]
      simp only [Int.natCast_succ,m]
      grind only

private theorem no_two {d : Int} (big : 2 < d) (div : d ∣ 2) : False :=
  (Int.not_le.mpr big) (Int.le_of_dvd (by decide) div)

private theorem repeated {x : Int} {n : Nat} (big : 3 ≤ n) (div : (n:Int) ∣ x)
    (eq : tr x (1+2*x) n - 2*x^n = 1 ∨ tr x (1+2*x) n - 2*x^n = -1) :
    x = 0 := by
  obtain ⟨h,rfl⟩ := div
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  let d := (k:Int)+3
  have large : 2 < d := by unfold d; omega
  have nz : d ≠ 0 := by omega
  obtain ⟨r,j⟩ := jet (d*h) (k+1)
  have ex : ∃ s : Int, tr (d*h) (1+2*(d*h)) (k+3) - 2*(d*h)^(k+3) =
      1 + d*(d*h)*(2+d*s) := by
    refine ⟨(2*d-3)*h + h*h*(r-2*(d*h)^k),?_⟩
    rw [j]
    simp only [Int.pow_succ,Int.natCast_succ]
    unfold d
    grind only
  obtain ⟨s,e⟩ := ex
  rw [show ((k+3:Nat):Int) = d by unfold d; omega] at eq ⊢
  rcases eq with a|a
  · have z : d*(d*h)*(2+d*s)=0 := by omega
    rcases Int.mul_eq_zero.mp z with z|z
    · exact (Int.mul_eq_zero.mp z).resolve_left nz
    · exact (no_two large ⟨-s,by grind only⟩).elim
  · have z : 2 = -(d*(d*h)*(2+d*s)) := by omega
    rw [Int.mul_assoc d, ← Int.mul_neg] at z
    exact (no_two large ⟨_,z⟩).elim

theorem scalar_zero {x y : Int} {p : Nat} (large : 2 ≤ p) (div : (p:Int) ∣ x)
    (eq : tr x y p - 2*x^p = 1) : x = 0 := by
  have f := factor x y p
  rw [eq] at f
  rcases sign_of_unit f with a|a
  · rw [show y=1+2*x by omega] at eq
    by_cases h : p=2
    · subst p
      simp only [tr] at eq
      grind only
    exact repeated (by omega) div (.inl eq)
  · rw [show y=-(1+2*(-x)) by omega] at eq
    by_cases h : p=2
    · subst p
      simp only [tr] at eq
      grind only
    have unit : (-1:Int)^p = 1 ∨ (-1:Int)^p = -1 := by
      clear eq f div h large
      induction p with
      | zero => simp
      | succ k ih => rw [Int.pow_succ]; omega
    have e := trace_neg (-x) (1+2*(-x)) p
    rw [Int.neg_neg] at e
    have power : (-x)^p = (-1:Int)^p * x^p := by
      rw [← Int.mul_pow]; simp
    have z := repeated (x := -x) (n := p) (by omega) (Int.dvd_neg.mpr div) (by
      rcases unit with u|u <;> rw [u] at e power <;> omega)
    omega

end Jones.Periodic
