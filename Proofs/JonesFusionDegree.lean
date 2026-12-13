import Init.Grind

/-!
# Four equal colors, unique leading fusion path

The skein formula and braid reduction are inputs from
notes/jones-handcuff-rational.md. The factorial computation uses
four times the t-degree, and path scores use twice the t-degree.
-/

namespace Jones.FusionDegree

def fac (k : Int) := k * (k-1)

def summand (n i j z : Int) :=
  fac (z+1) - 2*fac (z-n-i) - 2*fac (z-n-j) -
    fac (2*n-z) - 2*fac (n+i+j-z)

def prefactor (n i : Int) := 2*i + fac (n-i) + 2*fac i - fac (n+i+1)

def edge (n i j : Int) :=
  if i+j ≤ n then i+j-n else -(i+j-n)*(i+j-n)

theorem summand_step (n i j z : Int) (h : z ≤ 2*n) (h' : z ≤ n+i+j) :
    summand n i j (z-1) < summand n i j z := by
  have he : summand n i j z - summand n i j (z-1) =
            8 + 4*(2*n-z) + 8*(n+i+j-z) := by
    unfold summand fac
    grind
  omega

theorem leading_degree (n i j : Int) :
    prefactor n i + prefactor n j + summand n i j (min (2*n) (n+i+j)) =
      2 * edge n i j := by
  unfold edge
  split
  · rw [Int.min_eq_right (by omega)]
    unfold prefactor summand fac
    grind
  · rw [Int.min_eq_left (by omega)]
    unfold prefactor summand fac
    grind

theorem edge_symm (n i j : Int) : edge n i j = edge n j i := by
  unfold edge
  rw [Int.add_comm i j]

theorem edge_step (n i j : Int) (hi : 0 < i) (hj : j ≤ n) :
    1-2*i ≤ edge n i j - edge n (i-1) j ∧ edge n i j - edge n (i-1) j ≤ 1 := by
  by_cases h : i+j ≤ n
  · simp only [edge, ite_eq_left h, ite_eq_left (show i-1+j ≤ n by omega)]
    omega
  · have eq : edge n i j - edge n (i-1) j = 1-2*(i+j-n) := by
      unfold edge
      rw [ite_eq_right h]
      split
      · have : i = n-j+1 := by omega
        rw [this]
        grind
      · grind
    omega

def localScore (n a b m i : Int) :=
  edge n a i - m*i*(i+1) + edge n i b

theorem step (n a b m i : Int) (ha : a ≤ n) (hb : b ≤ n) (hi : 0 < i) :
    (2 ≤ m → localScore n a b m i < localScore n a b m (i-1)) ∧
    (m ≤ -2 → localScore n a b m (i-1) < localScore n a b m i) := by
  have x := edge_step n i a hi ha
  have y := edge_step n i b hi hb
  have he : m*i*(i+1) - m*(i-1)*(i-1+1) = 2*(m*i) := by grind
  unfold localScore
  rw [edge_symm n a i, edge_symm n a (i-1)]
  constructor
  · intro hm
    have := Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hi)
    omega
  · intro hm
    have := Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hi)
    omega

def winner (n m : Int) := if 2 ≤ m then 0 else n

theorem local_max (n a b m i : Int) (ha : a ≤ n) (hb : b ≤ n)
    (hi : 0 ≤ i) (hj : i ≤ n) (hm : 2 ≤ m ∨ m ≤ -2)
    (hne : i ≠ winner n m) :
    localScore n a b m i < localScore n a b m (winner n m) := by
  rcases hm with hm|hm
  · rw [winner, ite_eq_left hm] at hne ⊢
    have go (k : Nat) : 0 < (k : Int) →
        localScore n a b m k < localScore n a b m 0 := by
      induction k with
      | zero => omega
      | succ k ih =>
        intro h
        have h1 := (step n a b m (↑(k+1)) ha hb h).1 hm
        rw [show (↑(k+1) : Int)-1 = k by omega] at h1
        by_cases h0 : k = 0
        · subst k
          exact h1
        exact Int.lt_trans h1 (ih (by omega))
    simpa [Int.toNat_of_nonneg hi] using go i.toNat (by omega)
  · rw [winner, ite_eq_right (by omega)] at hne ⊢
    have go (k : Nat) : 0 < k →
        localScore n a b m i < localScore n a b m (i+k) := by
      induction k with
      | zero => omega
      | succ k ih =>
        intro _
        have h1 := (step n a b m (i+↑(k+1)) ha hb (by omega)).2 hm
        rw [show i+↑(k+1)-1 = i+k by omega] at h1
        by_cases h0 : k = 0
        · subst k
          simpa using h1
        exact Int.lt_trans (ih (by omega)) h1
    have h := go (n-i).toNat (by omega)
    rw [show i+↑(n-i).toNat = n by omega] at h
    exact h

/-- Each pair records the internal twist exponent and the channel chosen there. -/
abbrev Path := List (Int × Int)

def Valid (n : Int) : Path → Prop
  | [] => True
  | (m,i)::rest => (2 ≤ m ∨ m ≤ -2) ∧ 0 ≤ i ∧ i ≤ n ∧ Valid n rest

def score (n a b : Int) : Path → Int
  | [] => edge n a b
  | (m,i)::rest => edge n a i - m*i*(i+1) + score n i b rest

def best (n : Int) : Path → Path
  | [] => []
  | (m,_)::rest => (m, winner n m)::best n rest

theorem best_valid {n : Int} (hn : 0 ≤ n) (p : Path) (h : Valid n p) :
    Valid n (best n p) := by
  induction p with
  | nil => trivial
  | cons pair rest ih =>
    rcases pair with ⟨m,i⟩
    rw [Valid] at h
    rw [best, Valid]
    exact ⟨h.1, by unfold winner; split <;> omega,
            by unfold winner; split <;> omega, ih h.2.2.2⟩

theorem improve_first (n a b m i : Int) (rest : Path) (ha : a ≤ n) (hb : b ≤ n)
    (h : Valid n ((m,i)::rest)) (hne : i ≠ winner n m) :
    score n a b ((m,i)::rest) < score n a b ((m,winner n m)::rest) := by
  rw [Valid] at h
  rcases h with ⟨hm,hi,hj,hr⟩
  cases rest with
  | nil => exact local_max n a b m i ha hb hi hj hm hne
  | cons pair rest =>
    rcases pair with ⟨k,j⟩
    rw [Valid] at hr
    have := local_max n a j m i ha hr.2.2.1 hi hj hm hne
    unfold localScore at this
    simp only [score]
    omega

/-- All other channel assignments for this twist sequence have smaller degree. -/
theorem unique_max (n a b : Int) (p : Path) (ha : a ≤ n) (hb : b ≤ n)
    (h : Valid n p) (hne : p ≠ best n p) :
    score n a b p < score n a b (best n p) := by
  induction p generalizing a with
  | nil => exact False.elim (hne rfl)
  | cons pair rest ih =>
    rcases pair with ⟨m,i⟩
    have hl := h
    rw [Valid] at h
    rcases h with ⟨hm,hi,hj,hr⟩
    rw [best] at hne ⊢
    have hw : winner n m ≤ n := by unfold winner; split <;> omega
    by_cases ht : rest = best n rest
    · have hne' : i ≠ winner n m := by
        intro he
        apply hne
        rw [he, ← ht]
      rw [← ht]
      exact improve_first n a b m i rest ha hb hl hne'
    have htail := ih (winner n m) hw hr ht
    have tail : score n a b ((m,winner n m)::rest) <
        score n a b ((m,winner n m)::best n rest) := by
      simp only [score]
      omega
    by_cases he : i = winner n m
    · rw [he]
      exact tail
    exact Int.lt_trans (improve_first n a b m i rest ha hb hl he) tail

end Jones.FusionDegree
