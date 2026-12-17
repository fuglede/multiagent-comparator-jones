import ArborescentTopology.ReducedWords

/-!
# Commuting cyclically reduced words in a free product
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

theorem Runs.power (r : Runs i j x) (h : j ≠ i) (n : ℕ) (u : 0 < n) :
    Runs i j (x^n) ∧ len (x^n) = n * len x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases v : n = 0
    · simp [v,r]
    obtain ⟨p,q⟩ := ih (by omega)
    rw [pow_succ,p.add r h,q,Nat.succ_mul]
    exact ⟨p.glue r h,rfl⟩

theorem Runs.infinite (r : Runs i j x) (h : j ≠ i) : ¬ IsOfFinOrder x := by
  intro t
  obtain ⟨n,d,e⟩ := t.exists_pow_eq_one
  exact (r.power h n d).1.ne e

theorem Runs.orientation (r : Runs i j x) (s : Runs k l y) (h : j ≠ i)
    (t : Commute x y) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_cases a : j = k
  · subst k
    by_cases b : l = i
    · exact .inr ⟨b.symm,rfl⟩
    have d := r.loss s
    rw [t.eq,s.add r b] at d
    omega
  by_cases b : l = i
  · subst l
    have d := s.loss r
    rw [← t.eq,r.add s a] at d
    omega
  left
  exact (show ∀ i j k l : Bool, j ≠ i → j ≠ k → l ≠ i → i = k ∧ j = l by decide) i j k l h a b

theorem Runs.directed (r : Runs i j x) (h : j ≠ i) (t : Commute x y) (n : y ≠ 1) :
    Runs i j y ∨ Runs i j y⁻¹ := by
  obtain ⟨k,l,s⟩ := runs_of_ne n
  rcases r.orientation s h t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl s
  exact .inr s.reverse

theorem Runs.common (r : Runs i j x) (s : Runs i j y) (h : j ≠ i)
    (t : Commute x y) : x ^ len y = y ^ len x := by
  obtain ⟨a,b⟩ := r.power h (len y) s.positive
  obtain ⟨c,d⟩ := s.power h (len x) r.positive
  apply letters_inj
  have e := congrArg letters (t.pow_pow (len y) (len x)).eq
  rw [a.list c h,c.list a h] at e
  exact List.append_inj_left e (b.trans ((Nat.mul_comm ..).trans d.symm))

theorem Runs.same (r : Runs i j x) (s : Runs i j y) (a : Runs i j z) (h : j ≠ i)
    (t : Commute x y) (u : Commute x z) (d : len y = len z) : y = z := by
  have k := (r.common s h t).symm.trans ((congrArg (fun n => x ^ n) d).trans (r.common a h u))
  obtain ⟨n,b⟩ := Nat.exists_eq_succ_of_ne_zero r.positive.ne'
  rw [b] at k
  by_cases e : n = 0
  · simpa [e] using k
  have q := (s.power h n (by omega)).1
  have v := (a.power h n (by omega)).1
  rw [pow_succ',pow_succ'] at k
  apply letters_inj
  have g := congrArg letters k
  rw [s.list q h,a.list v h] at g
  exact List.append_inj_left g d

theorem Runs.central (r : Runs i j x) (s : Runs i j y) (a : Runs i j z) (h : j ≠ i)
    (t : Commute x y) (u : Commute x z) : Commute y z :=
  r.same (s.glue a h) (a.glue s h) h (t.mul_right u) (u.mul_right t)
    (by rw [s.add a h,a.add s h,add_comm])

theorem Runs.abelian (r : Runs i j x) (h : j ≠ i) (t : Commute x y) (u : Commute x z) :
    Commute y z := by
  by_cases l : y = 1
  · rw [l];exact Commute.one_left _
  by_cases m : z = 1
  · rw [m];exact Commute.one_right _
  rcases r.directed h t l with s|s <;> rcases r.directed h u m with a|a
  · exact r.central s a h t u
  · exact Commute.inv_right_iff.mp (r.central s a h t u.inv_right)
  · exact Commute.inv_left_iff.mp (r.central s a h t.inv_right u)
  exact Commute.inv_left_iff.mp (Commute.inv_right_iff.mp
    (r.central s a h t.inv_right u.inv_right))

end Jones.Arborescent.Pillow.Geometry.Reduced
