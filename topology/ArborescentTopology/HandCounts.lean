import ArborescentTopology.FiveLift

/-!
# A coefficient modulo five detects every hand count at a fixed length
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

abbrev Scores := ℤ → ℤ
abbrev Operator := AddMonoid.End Scores

theorem op_add (u v : Operator) (f : Scores) : (u+v) f = u f + v f := rfl
theorem op_smul (n : ℕ) (u : Operator) (f : Scores) : (n • u) f = n • (u f) := rfl

def shift (i : ℤ) : Operator where
  toFun f r := f (r-i)
  map_zero' := rfl
  map_add' _ _ := rfl

def delta (r : ℤ) : ℤ := if 5 ∣ r then 1 else 0

def step (i : ℤ) : Operator := 1 + choices • (shift i)

def tally (n p : ℕ) := ((step 1 ^ p * step (-1) ^ (n-p)) delta) 1

theorem step_commutes (i j) : Commute (step i) (step j) := by
  have t : Commute (shift i) (shift j) := by
    apply AddMonoidHom.ext
    intro f
    funext r
    change f (r-i-j) = f (r-j-i)
    rw [sub_right_comm]
  exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
    ((t.smul_left choices).smul_right choices))

theorem step_apply (i : ℤ) (f : Scores) (r : ℤ) :
    step i f r = f r + (choices:ℤ)*f (r-i) := by
  rw [step,op_add,op_smul,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
  rfl

theorem distinguish {k : ℕ} (a : 0 < k) {f : Scores}
    (h : ∃ w : Operator, f = delta + (5:ℕ) • w delta) :
    (step 1 ^ k) f 1 ≠ (step (-1) ^ k) f 1 := by
  obtain ⟨s,r,v,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd a.ne' 5 (by decide)
  obtain ⟨u,l⟩ := first_term choices_dvd (shift 1) s r
  obtain ⟨t,m⟩ := first_term choices_dvd (shift (-1)) s r
  intro e
  rw [step,step,l,m] at e
  simp only [op_add,op_smul,AddMonoid.End.one_apply,
    Pi.add_apply,Pi.smul_apply,add_right_inj] at e
  simp only [nsmul_eq_mul] at e
  have c : (↑(5^s * choices:ℕ):ℤ) ≠ 0 := by
    have := choices_pos
    positivity
  have g := mul_left_cancel₀ c e
  change (r:ℤ)*f 0 + (↑(5:ℕ):ℤ)*u f 1 = (r:ℤ)*f 2 + (↑(5:ℕ):ℤ)*t f 1 at g
  obtain ⟨w,b⟩ := h
  have q : f 0 = 1 + 5*w delta 0 := by rw [b,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul];norm_num [delta]
  have z : f 2 = 5*w delta 2 := by rw [b,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul];norm_num [delta]
  rw [q,z] at g
  apply v
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(r:ℤ)*w delta 2 + t f 1 - (r:ℤ)*w delta 0 - u f 1,?_⟩
  push_cast at *
  linarith

theorem tally_ne {p q n : ℕ} (u : p < q) (b : q ≤ n) : tally n q ≠ tally n p := by
  let d := q-p
  let W := (step 1 ^ p * step (-1) ^ (n-q))
  have h : ∃ w : Operator, W delta = delta + (5:ℕ) • w delta := by
    obtain ⟨w,e⟩ := unit_product choices_dvd (shift 1) (shift (-1)) p (n-q)
    exact ⟨w,by rw [show W = _ from e,op_add,AddMonoid.End.one_apply,op_smul]⟩
  have l : step 1 ^ q * step (-1) ^ (n-q) = step 1 ^ d * W := by
    rw [show step 1 ^ q = step 1 ^ d * step 1 ^ p by rw [← pow_add, Nat.sub_add_cancel u.le],mul_assoc]
  have r : step 1 ^ p * step (-1) ^ (n-p) = step (-1) ^ d * W := by
    rw [show n-p = d+(n-q) by unfold d;omega,pow_add,← mul_assoc,((step_commutes ..).pow_pow p d).eq,mul_assoc]
  rw [tally,tally,l,r]
  exact distinguish (k := d) (Nat.sub_pos_of_lt u) h

theorem tally_inj {p q n : ℕ} (a : p ≤ n) (b : q ≤ n) (e : tally n p = tally n q) :
    p = q := by
  rcases lt_trichotomy p q with l|l|l
  · exact (tally_ne l b e.symm).elim
  · exact l
  exact (tally_ne l a e).elim

end Jones.Arborescent.Pillow.Geometry.FiveLetter
