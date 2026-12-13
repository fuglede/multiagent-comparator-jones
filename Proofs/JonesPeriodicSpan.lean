import Init.Grind

/-!
# The scalar condition for a rational side tangle

Track the two Laurent coefficients of the lower row and its evaluation
at one. The first shear is the inverse lower generator. The recursive
list gives succeeding shears in reverse order. A last inverse lower
generator is applied in the closing formula for P.
-/

namespace Jones.Periodic.Side

structure Row where
  x : Int → Int
  z : Int → Int
  x1 : Int
  z1 : Int

def mono (k i : Int) : Int := if i=k then 1 else 0

def first : Row := ⟨mono 0, mono (-1), 1, 1⟩

def append (r : Row) : Bool → Row
  | true  => ⟨fun i => r.x (i-1), fun i => r.x i + r.z i, r.x1, r.x1+r.z1⟩
  | false => ⟨fun i => r.x i + r.z i, fun i => r.z (i+1), r.x1+r.z1, r.z1⟩

def row : List Bool → Row
  | [] => first
  | g::w => append (row w) g

def len (w : List Bool) := (row w).x1 + (row w).z1

def closing (w : List Bool) (i : Int) : Int :=
  let v := append (row w) false
  v.x i + v.z i - v.z (i-1)

private theorem before (w : List Bool) :
    1 ≤ (row w).x1 ∧ 1 ≤ (row w).z1 ∧
    ∃ a b : Int, b-a+1 ≤ len w ∧
       ∀ i, (i < a ∨ b < i) → (row w).x i = 0 ∧ (row w).z i = 0 := by
  induction w with
  | nil =>
    refine ⟨by decide,by decide,-1,0,by decide,?_⟩
    intro i hi
    simp only [row,first,mono]
    split <;> split <;> omega
  | cons g w ih =>
    obtain ⟨hx,hz,a,b,hab,supp⟩ := ih
    unfold len at hab
    cases g
    · refine ⟨?_,?_,a-1,b,?_,?_⟩
      · simp only [row,append]; omega
      · simp only [row,append]; omega
      · simp only [len,row,append]; omega
      intro i hi
      have := supp i (by omega)
      have := supp (i+1) (by omega)
      simp only [row,append]; omega
    · refine ⟨?_,?_,a,b+1,?_,?_⟩
      · simp only [row,append]; omega
      · simp only [row,append]; omega
      · simp only [len,row,append]; omega
      intro i hi
      have := supp i (by omega)
      have := supp (i-1) (by omega)
      simp only [row,append]; omega

theorem support (w : List Bool) :
    2 ≤ len w ∧ ∃ a b : Int, b-a ≤ len w ∧
       ∀ i, (i < a ∨ b < i) → closing w i = 0 := by
  obtain ⟨hx,hz,a,b,hab,supp⟩ := before w
  refine ⟨by unfold len; omega,a-1,b,by omega,?_⟩
  intro i hi
  simp only [closing,append,Int.sub_add_cancel]
  have := supp i (by omega)
  have := supp (i+1) (by omega)
  omega

def series (l i : Int) := if 0 ≤ i ∧ i < l then (1 : Int) else 0

/-- Coefficient of (1-y+y²)[l] + (1-y)(y+y⁻¹). -/
def target (l i : Int) :=
  series l i - series l (i-1) + series l (i-2) +
  mono 1 i + mono (-1) i - mono 2 i - mono 0 i

private theorem ends (l : Int) (hi : 2 ≤ l) :
    target l (-1) = 1 ∧ target l (l+1) = 1 := by
  simp [target,series,mono]
  split <;> omega

/-- The sign and degree shift allow any central factor. -/
theorem incompatible (w : List Bool) (p sign shift : Int) (big : 1 < p)
    (eq : ∀ i, p ∣ target (len w) i - sign * closing w (i-shift)) : False := by
  obtain ⟨hi,a,b,bound,supp⟩ := support w
  obtain ⟨lo,up⟩ := ends (len w) hi
  have inside (i : Int) (unit : target (len w) i = 1) :
      a ≤ i-shift ∧ i-shift ≤ b := by
    by_cases h : i-shift < a ∨ b < i-shift
    · have e := eq i
      rw [unit,supp _ h,Int.mul_zero,Int.sub_zero] at e
      have := Int.le_of_dvd (by decide) e
      omega
    · omega
  have := inside _ lo
  have := inside _ up
  omega

end Jones.Periodic.Side
