import Proofs.FourStrandDiskDegrees

/-!
# Cancellation at the two ends of the three-block parabolic trace

Each block has a list of nonzero internal exponents. The gap belongs
to the other outer strand and can be zero. After division by the product
of the three central entries each bypass starts with two explicit terms.
The braid normal form and the trace expansion are in the companion note.
-/

namespace Jones.TL₄.ParabolicBlocks
open DiskDegrees

structure Block where
  gap : Int
  powers : List Int

namespace Block

def flip (b : Block) : Block := ⟨-b.gap, b.powers.map (-·)⟩
def charge (b : Block) : Int := b.gap + b.powers.sum
def height (b : Block) : Int := 1 + b.powers.length + (b.powers.map (max 0 ·)).sum
def shift (b : Block) : Int := b.gap - b.height
def lead (b : Block) : Int := -sign (b.powers.map (-·))
def loss (b : Block) : Int := 1 + excess b.powers

theorem flip_charge (b : Block) : b.flip.charge = -b.charge := by
  have negsum (l : List Int) : (l.map (-·)).sum = -l.sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  simp only [charge, flip, negsum]
  omega

theorem positive (b : Block) : 1 ≤ b.height ∧ 1 ≤ b.loss := by
  suffices h : ∀ l : List Int, 0 ≤ (l.map (max 0 ·)).sum ∧ 0 ≤ excess l by
    have := h b.powers
    unfold height loss
    omega
  intro l
  induction l with
  | nil => decide
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, excess]
    split <;> omega

theorem signs (b : Block) : b.lead = 1 ∨ b.lead = -1 := by
  have := sign_unit (b.powers.map (-·))
  unfold lead
  omega

private theorem units (l : List Int) (h : excess l = 0) :
    ((l.length : Int) + (l.map (max 0 ·)).sum + l.sum) % 6 =
      (if sign (l.map (-·)) = 1 then 0 else 3) := by
  induction l with
  | nil => decide
  | cons i l ih =>
    have pos := (positive ⟨0,l⟩).2
    change 1 ≤ 1 + excess l at pos
    have hi : i = 1 ∨ i = -1 := by unfold excess at h; split at h <;> omega
    have rest : excess l = 0 := by unfold excess at h; split at h <;> omega
    specialize ih rest
    have := sign_unit (l.map (-·))
    rcases hi with rfl|rfl <;>
      simp only [List.map_cons, List.sum_cons, List.length_cons, sign] <;> grind

theorem residue (b : Block) (shift0 : b.shift = 0) (neg : b.lead = -1)
    (loss1 : b.loss = 1) : b.charge % 6 = 1 := by
  unfold loss at loss1
  unfold lead at neg
  have := units b.powers (by omega)
  unfold shift height at shift0
  unfold charge
  split at this <;> omega

/-- Only use at degrees at least shift - 1. -/
def term (b : Block) (k : Int) : Int :=
  if b.shift = k then b.lead else if b.shift = k+1 then -(b.lead*b.loss) else 0

end Block

/-- Vanishing of the normalized trace coefficients that can be read
from just the first two terms of each of the three bypasses. -/
def Cancels (a b c : Block) : Prop :=
  ∀ k : Int, -1 ≤ k → a.shift ≤ k+1 → b.shift ≤ k+1 → c.shift ≤ k+1 →
    (if k = 0 then 1 else 0) + a.term k + b.term k + c.term k = 0

theorem Cancels.exchange {a b c : Block} (h : Cancels a b c) : Cancels a c b := by
  intro k hk ha hc hb
  have := h k hk ha hb hc
  omega

theorem Cancels.cycle {a b c : Block} (h : Cancels a b c) : Cancels b c a := by
  intro k hk hb hc ha
  have := h k hk ha hb hc
  omega

/-- If the other two gaps are nonpositive and one strictly negative,
both top terms force the whole positive block and the neutral block. -/
theorem singleton {a b c : Block} (h : Cancels a b c)
    (hb : b.gap ≤ 0) (hc : c.gap < 0) :
    a.charge % 6 = 1 ∧ b.gap = 0 ∧ b.charge = 0 := by
  have hbs : b.shift ≤ -1 := by unfold Block.shift; have := b.positive; omega
  have hcs : c.shift ≤ -2 := by unfold Block.shift; have := c.positive; omega
  have hs : a.shift ≤ 0 := by
    apply Classical.byContradiction
    intro bad
    have top := h a.shift (by omega) (by omega) (by omega) (by omega)
    have := a.signs
    unfold Block.term at top
    grind
  have top := h 0 (by decide) (by omega) (by omega) (by omega)
  have he : a.shift = 0 ∧ a.lead = -1 := by
    unfold Block.term at top
    grind
  have second := h (-1) (by decide) (by omega) (by omega) (by omega)
  have hp : a.loss = 1 ∧ b.shift = -1 := by
    unfold Block.term at second
    rw [he.2] at second
    have := a.positive
    have := b.signs
    grind
  have hb₀ : b.gap = 0 ∧ b.powers = [] := by
    have low : 0 ≤ (b.powers.map (max 0 ·)).sum := by
      generalize b.powers = l
      induction l with
      | nil => decide
      | cons i l ih => simp only [List.map_cons, List.sum_cons]; omega
    have eq := hp.2
    unfold Block.shift Block.height at eq
    have len : b.powers.length = 0 := by omega
    exact ⟨by omega, List.eq_nil_of_length_eq_zero len⟩
  exact ⟨a.residue he.1 he.2 hp.1, hb₀.1, by simp [Block.charge, hb₀.1, hb₀.2]⟩

private theorem some_pos {a b c : Block} (h : Cancels a b c) :
    0 < a.gap ∨ 0 < b.gap ∨ 0 < c.gap := by
  apply Classical.byContradiction
  intro bad
  have := a.positive
  have := b.positive
  have := c.positive
  have top := h 0 (by decide) (by unfold Block.shift; omega)
    (by unfold Block.shift; omega) (by unfold Block.shift; omega)
  unfold Block.term Block.shift at top
  grind

private theorem mixed {a b c : Block}
    (hi : Cancels a b c) (lo : Cancels a.flip b.flip c.flip)
    (ha : 0 < a.gap) (hc : c.gap < 0) :
    (a.charge+b.charge+c.charge) % 6 = 0 := by
  have neg := @singleton c.flip b.flip a.flip lo.cycle.cycle.exchange
  have n : a.flip.gap < 0 := by simp [Block.flip, ha]
  have zero : b.gap = 0 := by
    by_cases h : b.gap ≤ 0
    · exact (singleton hi h hc).2.1
    have := (neg (by change -b.gap ≤ 0; omega) n).2.1
    change -b.gap = 0 at this
    omega
  have first := singleton hi (by omega) hc
  have last := (neg (by change -b.gap ≤ 0; omega) n).1
  rw [Block.flip_charge] at last
  omega

private theorem first_pos {a b c : Block}
    (hi : Cancels a b c) (lo : Cancels a.flip b.flip c.flip)
    (ha : 0 < a.gap) : (a.charge+b.charge+c.charge) % 6 = 0 := by
  rcases some_pos lo with h|h|h
  · change 0 < -a.gap at h
    omega
  · change 0 < -b.gap at h
    have := mixed hi.exchange lo.exchange ha (by omega)
    omega
  · change 0 < -c.gap at h
    exact mixed hi lo ha (by omega)

/-- Cancellation at both ends forces the sum of all exponents of the
outer generators to be divisible by six, incompatible with a knot. -/
theorem six_dvd_of_both_ends {a b c : Block}
    (hi : Cancels a b c) (lo : Cancels a.flip b.flip c.flip) :
    6 ∣ a.charge+b.charge+c.charge := by
  rcases some_pos hi with h|h|h
  · have := first_pos hi lo h
    omega
  · have := first_pos hi.cycle lo.cycle h
    omega
  · have := first_pos hi.cycle.cycle lo.cycle.cycle h
    omega

end Jones.TL₄.ParabolicBlocks
