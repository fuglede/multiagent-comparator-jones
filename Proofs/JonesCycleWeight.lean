import Init.Grind

/-!
# Parity of the cycle weight in the Jones expansion

See notes/jones-annular-cycles.md. The input is any list of pairs
of alternating edge labels. In particular it may come from any
cyclic order of the vertices along the knot. The tensor reduction
to this signed coloring sum is a paper argument.
-/

namespace Jones.CycleWeight

inductive Color where
  | r | g | b
  deriving DecidableEq

open Color

abbrev Crossings := List (Nat × Nat)

/-- Each alternating pair of differently colored edges costs one sign. -/
def sign (colors : List Color) : Crossings → Int
  | [] => 1
  | (i,j) :: xs =>
    if colors[i]? = colors[j]? then sign colors xs else -sign colors xs

theorem sign_odd (cs : List Color) (xs : Crossings) :
    sign cs xs % 2 = 1 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p
    rw [sign]
    split <;> omega

theorem sign_map (f : Color → Color) (hf : Function.Injective f)
    (cs : List Color) (xs : Crossings) : sign (cs.map f) xs = sign cs xs := by
  have inj (a b : Option Color) : a.map f = b.map f ↔ a = b := by
    cases a <;> cases b <;> simp [hf.eq_iff]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p
    simp only [sign, List.getElem?_map, inj, ih]

/-- Sum all branches other than the color just used. -/
def next (v : Color → Int) (c : Color) : Int := v r + v g + v b - v c

theorem next_map (f : Color → Color) (hf : Function.Injective f)
    (v : Color → Int) (c : Color) : next v (f c) = next (fun a => v (f a)) c := by
  have rg : f r ≠ f g := fun h => by cases hf h
  have gb : f g ≠ f b := fun h => by cases hf h
  have br : f b ≠ f r := fun h => by cases hf h
  simp only [next]
  generalize f r = u, f g = v', f b = w at *
  cases u <;> cases v' <;> cases w <;> first | contradiction | omega

/-- Proper color continuations, with the closing constraint at the leaf.
The partial word is stored in reverse order. -/
def walk (xs : Crossings) (a : Color) (cs : List Color) (c : Color) : Nat → Int
  | 0 => if a = c then 0 else sign (c :: cs) xs
  | n+1 => next (fun d => walk xs a (c :: cs) d n) c

theorem walk_map (xs : Crossings) (f : Color → Color) (hf : Function.Injective f)
    (a : Color) (cs : List Color) (c : Color) (n : Nat) :
    walk xs (f a) (cs.map f) (f c) n = walk xs a cs c n := by
  induction n generalizing cs c with
  | zero =>
    simp only [walk, hf.eq_iff, ← List.map_cons, sign_map f hf]
  | succ n ih =>
    rw [walk, walk, next_map f hf, ← List.map_cons]
    simp only [ih]

/-- The parity of the signed sum is independent of the remaining length. -/
theorem walk_parity (xs : Crossings) (cs : List Color) (c : Color) (n : Nat) :
    walk xs r cs c n % 2 = if c = r then 0 else 1 := by
  induction n generalizing cs c with
  | zero =>
    rw [walk]
    cases c <;> simp [sign_odd]
  | succ n ih =>
    have hr := ih (c :: cs) r
    have hg := ih (c :: cs) g
    have hb := ih (c :: cs) b
    rw [walk, next]
    cases c <;> simp at hr hg hb ⊢ <;> omega

def branch (xs : Crossings) (n : Nat) (a c : Color) : Int := walk xs a [a] c n

theorem branch_eq (xs : Crossings) (n : Nat) (a c : Color) (h : a ≠ c) :
    branch xs n a c = branch xs n r g := by
  have aux (u v w : Color) (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u) :
      branch xs n u v = branch xs n r g := by
    let f : Color → Color := fun | r => u | g => v | b => w
    have hf : Function.Injective f := by
      intro i j
      cases i <;> cases j <;> simp [f] <;> grind
    exact walk_map xs f hf r [r] g n
  cases a <;> cases c <;>
    first | contradiction | exact aux _ _ r h (by decide) (by decide)
          | exact aux _ _ g h (by decide) (by decide)
          | exact aux _ _ b h (by decide) (by decide)

/-- Signed sum over all proper three-colorings of a cycle of size n+2.
The edge labels for xs are numbered from the last edge backwards. -/
def weight (xs : Crossings) (n : Nat) : Int :=
  branch xs n r g + branch xs n r b + branch xs n g r +
  branch xs n g b + branch xs n b r + branch xs n b g

theorem weight_mod (xs : Crossings) (n : Nat) : weight xs n % 12 = 6 := by
  have ho : branch xs n r g % 2 = 1 := walk_parity xs [r] g n
  unfold weight
  rw [branch_eq xs n r b (by decide), branch_eq xs n g r (by decide),
      branch_eq xs n g b (by decide), branch_eq xs n b r (by decide),
      branch_eq xs n b g (by decide)]
  omega

theorem weight_ne_zero (xs : Crossings) (n : Nat) : weight xs n ≠ 0 := by
  have := weight_mod xs n
  omega

/-- Each integer is the product of the edge sums on that cycle, after
dividing out any common power of two. -/
def coefficient (n : Nat) : List (Crossings × Int) → Int
  | [] => 0
  | (xs,m) :: rest => weight xs n * m + coefficient n rest

theorem coefficient_mod (n : Nat) (cycles : List (Crossings × Int)) :
    coefficient n cycles % 12 = 6 * ((cycles.map Prod.snd).sum % 2) := by
  induction cycles with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨xs,m⟩
    simp only [coefficient, List.map_cons, List.sum_cons]
    have h : (weight xs n * m) % 12 = (6 * m) % 12 := by
      rw [Int.mul_emod, weight_mod, Int.mul_emod 6 m 12]
      rfl
    omega

theorem coefficient_ne_zero (n : Nat) (cycles : List (Crossings × Int))
    (odd : (cycles.map Prod.snd).sum % 2 = 1) : coefficient n cycles ≠ 0 := by
  have := coefficient_mod n cycles
  omega

end Jones.CycleWeight
