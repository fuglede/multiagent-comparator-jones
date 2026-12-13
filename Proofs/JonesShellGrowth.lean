import Init.Grind

/-!
# Local growth through arbitrary six-end shells

The scalar estimates use r = sqrt 3. The lower bound for u uses
r >= 3/2 and the upper bound for m uses r <= 7/4. The diagrammatic
inputs and notation are in notes/jones-shell-growth.md.
-/

namespace Jones.ShellGrowth
open Lean.Grind Std Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure State (R : Type) where
  u : R
  m : R
  g : R

def Good (s : State R) : Prop := 1 ≤ s.g ∧ 1 ≤ s.u ∧ s.m ≤ 6*s.g*s.u

structure Step (s t : State R) (a n : R) : Prop where
  big : 12*s.g*t.g ≤ a
  size : 1 ≤ t.g
  norm : 1 ≤ n
  read : 3*n*a*s.u ≤ 2*t.u + 2*t.g*n*s.m
  error : 4*t.m ≤ 4*s.m + 12*a*s.u + t.g*n*(4*s.m+7*a*s.u)

inductive Path : State R → R → Prop
  | start {s : State R} (g : Good s) : Path s 1
  | next {s t : State R} {a n b : R} : Path s b → Step s t a n → Path t (a*n*b)

variable {s t : State R} {a n b : R}

theorem growth (g : Good s) (h : Step s t a n) :
    Good t ∧ a*n*s.u ≤ t.u ∧ 12 ≤ a*n := by
  obtain ⟨hg,hu,hm⟩ := g
  obtain ⟨big,size,norm,rd,err⟩ := h
  have hp : 0 ≤ t.g := by grind
  have np : 0 ≤ n := by grind
  have up : 0 ≤ s.u := by grind
  have gg := mul_le_mul_of_nonneg_right hg hp
  have ga := mul_le_mul_of_nonneg_left size (show 0 ≤ s.g by grind)
  have ha : 12 ≤ a := by grind
  have ap := mul_le_mul_of_nonneg_left norm (show 0 ≤ a by grind)
  have ag := mul_le_mul_of_nonneg_right big up
  have gm := mul_le_mul_of_nonneg_left hm hp
  have z := mul_le_mul_of_nonneg_left (show 2*t.g*s.m ≤ a*s.u by grind) np
  have low : a*n*s.u ≤ t.u := by grind
  have au := mul_le_mul_of_nonneg_left hu (show 0 ≤ a by grind)
  have an := mul_le_mul_of_nonneg_right norm (show 0 ≤ a*s.u by grind)
  have md : 2*s.m ≤ a*s.u := by have := mul_le_mul_of_nonneg_right ga up; grind
  have gnm := mul_le_mul_of_nonneg_left md
    (mul_nonneg hp np)
  have gnu := mul_le_mul_of_nonneg_right size (show 0 ≤ n*a*s.u by grind)
  have endg := mul_le_mul_of_nonneg_left low hp
  unfold Good
  grind

theorem invariant (p : Path s b) : Good s ∧ b ≤ s.u := by
  induction p with
  | start g => exact ⟨g,g.2.1⟩
  | next _ h ih =>
    obtain ⟨g,inc,pos⟩ := growth ih.1 h
    exact ⟨g,le_trans (mul_le_mul_of_nonneg_left ih.2 (by grind)) inc⟩

/-- After at least one shell, the closing derivative dominates the
product of the twist magnitudes and transition magnitudes. -/
theorem derivative (p : Path s b) (h : Step s t a n) {k D : R}
    (big : 12*t.g ≤ k) (close : 3*k*t.u ≤ D+6*k+3*t.m) :
    k*(a*n*b) ≤ D ∧ 0 < D := by
  obtain ⟨g,inc,pos⟩ := growth (invariant p).1 h
  have := mul_le_mul_of_nonneg_left (invariant p).1.2.1 (show 0 ≤ a*n by grind)
  have := mul_le_mul_of_nonneg_right big (show 0 ≤ t.u by grind)
  obtain ⟨hg,hu,hm⟩ := g
  have kp : 0 ≤ k := by grind
  have := mul_le_mul_of_nonneg_left (show 12 ≤ t.u by grind) kp
  have := mul_le_mul_of_nonneg_left (invariant (p.next h)).2 kp
  grind

end Jones.ShellGrowth
