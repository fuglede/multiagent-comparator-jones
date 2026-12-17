import ArborescentTopology.TriangleAngles

/-!
# Trace greater than two gives infinite order even modulo sign
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

theorem grows {a : ℕ → ℝ} {r : ℝ} (h : 2 < r) (s : a 0 = 1) (t : 1 < a 1)
    (e : ∀ n, a (n+2) = r*a (n+1)-a n) (n : ℕ) :
    1 ≤ a n ∧ a n < a (n+1) := by
  induction n with
  | zero => exact ⟨s.ge,s.symm ▸ t⟩
  | succ n ih =>
    have d := ih.1.trans ih.2.le
    exact ⟨d,by rw [e]; nlinarith [mul_lt_mul_of_pos_right h (by linarith : 0 < a (n+1))]⟩

theorem unbounded {s : Action} {f : Pair → Pair} {r : ℝ} (h : 2 < r)
    (a : Recurrence f r) (k : ∀ z, s (pt z) = pt (f z))
    (x : Pair) (eval : Pair → ℝ)
    (u : eval x = 1) (v : eval (-x) = -1) (w : 1 < eval (f x))
    (d : ∀ y, eval ((r:ℂ) • f y - y) = r*eval (f y) - eval y)
    (n : ℕ) (p : 0 < n) : s^n ≠ 1 := by
  intro t
  have b : Function.Semiconj pt f s := fun z => (k z).symm
  have j : pt (f^[n] x) = pt x := by
    rw [b.iterate_right,← Equiv.Perm.coe_pow,t,Equiv.Perm.one_apply]
  let g (m : ℕ) := eval (f^[m] x)
  have e (m : ℕ) : g (m+2) = r*g (m+1)-g m := by
    unfold g
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',a,d]
  have z : 1 < eval (f^[n] x) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    obtain ⟨l,c⟩ := grows (a := g) h u w e m
    exact l.trans_lt c
  rcases (same _ _).mp j with j|j
  · rw [j,u] at z
    exact (lt_irrefl _ z)
  rw [j,v] at z
  linarith

theorem large_trace {a b c d : ℂ} {r : ℝ} {s : Action} (h : 2 < r)
    (e : a*d-b*c = 1) (t : a+d = r)
    (k : ∀ z, s (pt z) = pt (linear a b c d z)) (n : ℕ) (p : 0 < n) : s^n ≠ 1 := by
  have j := congrArg Complex.re t
  rw [add_re,ofReal_re] at j
  rcases lt_or_ge 1 a.re with l|l
  · refine unbounded h (recurrence e t) k (1,0) (fun z => z.1.re)
      (by simp) (by simp) (by simpa [linear]) ?_ n p
    intro y
    simp
  have v : 1 < d.re := by linarith
  refine unbounded h (recurrence e t) k (0,1) (fun z => z.2.re)
    (by simp) (by simp) (by simpa [linear]) ?_ n p
  intro y
  simp

end Jones.Arborescent.Pillow.Geometry.Triangle
