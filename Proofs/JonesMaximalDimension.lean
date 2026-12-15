import Init.Grind

/-!
# Jones twist families at the dimension bound

See notes/jones-maximal-dimension.md for the knot and matrix arguments.
The character independence lemma uses translation to eliminate one
coefficient at a time and requires no division.
-/

namespace Jones.MaximalDimension
open Lean.Grind

/-- Dimensions over Q and the conclusion at equality. -/
theorem dimensions (c d g r a : Nat) (rank : 2*g ≤ r)
    (image : d+r ≤ a+c) (isotropic : a+d ≤ c) :
    d+g ≤ c ∧ (d+g = c → r = 2*g ∧ a = g) := by omega

/-- Number of distinct nonzero restrictions. -/
theorem groupCount (g b k h : Nat) (image : 2*g ≤ k+b)
    (span : k ≤ h) (equations : h ≤ b) :
    2*g ≤ h+b ∧ (b = g → h = g ∧ k = g) := by omega

/-- Polarization of the half-sum of the binary coordinates. -/
theorem halfSum (s t u h k l overlap : Int)
    (first : s = 2*h) (second : t = 2*k) (both : u = 2*l)
    (binary : u = s+t-2*overlap) : (l-h-k)%2 = overlap%2 := by omega

variable {G ι : Type}

def value (p : ι → G → Int) (s : List ι) (a : ι → Int) (x : G) : Int :=
  (s.map fun i => a i * p i x).sum

/-- One step of the translation argument for (8). -/
theorem translate (op : G → G → G) (p : ι → G → Int)
    (mul : ∀ i z x, p i (op z x) = p i z * p i x)
    (s : List ι) (a : ι → Int) (z x : G) (b : Int) :
    value p s (fun i => a i*(p i z-b)) x =
    value p s a (op z x)-b*value p s a x := by
  induction s with
  | nil => simp [value]
  | cons i s ih =>
    simp only [value, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul i]
    grind

/-- In a vanishing linear combination a character distinguishable from
every other character has zero coefficient. The index list may contain
repetitions away from the character being isolated. -/
theorem independent (op : G → G → G) (unit : G) (p : ι → G → Int)
    (mul : ∀ i z x, p i (op z x) = p i z * p i x)
    (target : G → Int) (one : target unit = 1)
    (prod : ∀ z x, target (op z x) = target z * target x)
    (s : List ι) (a : ι → Int) (c : Int)
    (distinct : ∀ i ∈ s, ∃ z, target z ≠ p i z)
    (relation : ∀ x, c*target x+value p s a x = 0) : c = 0 := by
  induction s generalizing a c with
  | nil => simpa [value, one] using relation unit
  | cons i s ih =>
    obtain ⟨z, ne⟩ := distinct i (by simp)
    have h : c*(target z-p i z) = 0 := by
      apply ih (fun j => a j*(p j z-p i z))
      · intro j hj
        exact distinct j (List.mem_cons_of_mem _ hj)
      · intro x
        rw [translate op p mul]
        have e₁ := relation (op z x)
        have e₂ := relation x
        simp only [value, List.map_cons, List.sum_cons] at e₁ e₂ ⊢
        rw [prod, mul i] at e₁
        grind
    exact (Int.mul_eq_zero.mp h).resolve_right (by omega)

/-- On a difference supported on two sites in the same class, the
constant character forces the two coefficients to agree. -/
theorem pairDirection (s t : Int) (a : s = -1 ∨ s = 1) (b : t = -1 ∨ t = 1) :
    s*s+t*(-t) = 0 ∧ (s-t = 0 → s = t) := by grind

/-- A nonzero difference between two binary rows in a rectangle
persists on every column. -/
theorem rectangle (a b c d : Int) (bits : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
    (c = 0 ∨ c = 1) ∧ (d = 0 ∨ d = 1))
    (mixed : a-b-c+d = 0) (change : a ≠ c) :
    a = b ∧ c = d ∧ b ≠ d := by omega

/-- If the sum of all the rank drops attains the upper bound then
every individual drop attains it. -/
theorem drops (s : List Nat) (bound : ∀ x ∈ s, x ≤ 2)
    (sharp : s.sum = 2*s.length) : ∀ x ∈ s, x = 2 := by
  have aux (l : List Nat) (h : ∀ x ∈ l, x ≤ 2) : l.sum ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have := h a (by simp)
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [List.sum_cons, List.length_cons]
      omega
  induction s with
  | nil => simp
  | cons a t ih =>
    have first := bound a (by simp)
    have rest : ∀ x ∈ t, x ≤ 2 := fun x hx => bound x (List.mem_cons_of_mem _ hx)
    have := aux t rest
    rw [List.sum_cons, List.length_cons] at sharp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih rest (by omega) x hx

end Jones.MaximalDimension
