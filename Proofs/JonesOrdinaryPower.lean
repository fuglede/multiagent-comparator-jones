import Init.Grind

/-!
# Ordinary powers from the first two residues

For the Jones identity of an ordinary power, two coefficient congruences
at a prime power d already imply the full residue obstruction.
-/

namespace Jones.PowerResidues

/-- Indicator of a contribution to residue zero. -/
def hit (d x : Int) : Int := if d ∣ x then 1 else 0

def OrdinaryCoefficients (p d N h : Int) : Prop :=
  p ∣ (1 + hit d N + hit d (h+2) - hit d (N+1) - hit d 1 - hit d h) ∧
  p ∣ (hit d (-1) + hit d (N-1) + hit d (h+1) - hit d N - 1 - hit d (h-1))

private theorem small (a b : Int) (pos : 0 < b) (lt : b < a) : ¬ a ∣ b :=
  fun dvd => (Int.not_le.mpr lt) (Int.le_of_dvd pos dvd)

private theorem zero_choice {p d N h : Int} (large : 1 < d) (cop : ¬d ∣ N)
    (prime : 2 ≤ p) (eq : OrdinaryCoefficients p d N h) :
    d ∣ N+1 ∨ d ∣ h ∨ (p=2 ∧ d ∣ h+2) := by
  by_cases hp : d ∣ N+1
  · exact .inl hp
  by_cases hh : d ∣ h
  · exact .inr (.inl hh)
  have e := eq.1
  have one := small d 1 (by decide) large
  simp only [hit, cop, hp, hh, one, ↓reduceIte] at e
  split at e
  · exact .inr (.inr ⟨by have := Int.le_of_dvd (by decide) e; omega, by assumption⟩)
  · exact (small p _ (by decide) (by omega) e).elim

private theorem one_choice {d N h : Int} (large : 1 < d) (cop : ¬d ∣ N)
    (eq : OrdinaryCoefficients 2 d N h) :
    d ∣ N-1 ∨ d ∣ h+1 ∨ d ∣ h-1 := by
  by_cases hp : d ∣ N-1
  · exact .inl hp
  by_cases hh : d ∣ h+1
  · exact .inr (.inl hh)
  by_cases hh' : d ∣ h-1
  · exact .inr (.inr hh')
  have e := eq.2
  have one := small d 1 (by decide) large
  simp only [hit, cop, hp, hh, hh', Int.dvd_neg, one, ↓reduceIte] at e
  omega

private theorem twice {d x : Int} (h : d ∣ x) : d ∣ 2*x :=
  Int.dvd_mul_of_dvd_right h

theorem ordinary {p d N h : Int} (large : 1 < d) (cop : ¬d ∣ N)
    (prime : 2 ≤ p) (even : p=2 → 2 ∣ d)
    (shift : d ∣ N-1-2*h) (eq : OrdinaryCoefficients p d N h) :
    d ∣ N-1 ∨ d ∣ N+1 := by
  rcases zero_choice large cop prime eq with plus|z|⟨rfl,z⟩
  · exact .inr plus
  · left
    have := Int.dvd_add shift (twice z)
    rw [Int.sub_add_cancel] at this
    exact this
  · have h2 := Int.dvd_trans (even rfl) z
    rcases one_choice large cop eq with minus|k|k
    · exact .inl minus
    · have := Int.dvd_trans (even rfl) k; omega
    · have := Int.dvd_trans (even rfl) k; omega

theorem ordinary_two {d N h : Int} (large : 8 ≤ d) (cop : ¬d ∣ N)
    (even : 2 ∣ d) (shift : 2*d ∣ N-1-2*h) (eq : OrdinaryCoefficients 2 d N h) :
    2*d ∣ N-1 ∨ 2*d ∣ N+1 := by
  have div : d ∣ N-1-2*h := Int.dvd_trans (Int.dvd_mul_left ..) shift
  have hi : 1 < d := by omega
  have no2 := small d 2 (by decide) (by omega)
  have no4 := small d 4 (by decide) (by omega)
  rcases ordinary hi cop (by decide) (fun _ => even) div eq with minus|plus
  · rcases zero_choice hi cop (by decide) eq with both|z|⟨_,z⟩
    · have := Int.dvd_sub both minus
      rw [show N+1-(N-1)=2 by omega] at this
      exact (no2 this).elim
    · have := Int.dvd_add shift (Int.mul_dvd_mul_left 2 z)
      rw [Int.sub_add_cancel] at this
      exact .inl this
    · have := Int.dvd_sub (Int.dvd_add div (twice z)) minus
      rw [show N-1-2*h+2*(h+2)-(N-1)=4 by omega] at this
      exact (no4 this).elim
  · rcases one_choice hi cop eq with both|z|z
    · have := Int.dvd_sub plus both
      rw [show N+1-(N-1)=2 by omega] at this
      exact (no2 this).elim
    · have := Int.dvd_add shift (Int.mul_dvd_mul_left 2 z)
      rw [show N-1-2*h+2*(h+1)=N+1 by omega] at this
      exact .inr this
    · have := Int.dvd_sub plus (Int.dvd_add div (twice z))
      rw [show N+1-(N-1-2*h+2*(h-1))=4 by omega] at this
      exact (no4 this).elim

end Jones.PowerResidues
