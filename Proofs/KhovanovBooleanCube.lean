import Statement

/-!
# Contracting a Boolean cube in characteristic two

Free coordinates carry the two-term differential from false to true.
Frozen coordinates carry no edge. Any free coordinate gives an explicit
contraction, using the reverse of the edge in that coordinate.
-/

namespace Jones.Khovanov.BooleanCube

abbrev Bits (n : Nat) := Fin n → Bool
abbrev Cochain (n : Nat) := Bits n → Bool

def set (bits : Bits n) (i : Fin n) (v : Bool) : Bits n :=
  fun j => if j = i then v else bits j

@[simp] theorem set_here (bits : Bits n) (i : Fin n) (v : Bool) : set bits i v i = v := by
  simp [set]

theorem set_other (bits : Bits n) {i j : Fin n} (v : Bool) (ne : j ≠ i) :
    set bits i v j = bits j := by simp [set, ne]

theorem set_restore (bits : Bits n) (i : Fin n) (v : Bool) : set (set bits i v) i (bits i) = bits := by
  funext j
  by_cases h : j = i <;> simp [set, h]

theorem set_comm (bits : Bits n) {i j : Fin n} (ne : i ≠ j) (u v : Bool) :
    set (set bits i u) j v = set (set bits j v) i u := by
  funext k
  by_cases h₁ : k = i <;> by_cases h₂ : k = j <;> simp_all [set]

private def sum (xs : List α) (f : α → Bool) : Bool :=
  xs.foldr (fun x z => f x ^^ z) false

private theorem sum_congr {xs : List α} {f g : α → Bool} (h : ∀ a ∈ xs, f a = g a) :
    sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (f a ^^ sum rest f) = (g a ^^ sum rest g)
    rw [h a (.head _), ih (fun x hx => h x (.tail _ hx))]

@[simp] private theorem sum_zero (xs : List α) :
    sum xs (fun _ => false) = false := by
  induction xs <;> simp_all [sum]

private theorem sum_xor (xs : List α) (f g : α → Bool) :
    sum xs (fun a => f a ^^ g a) = (sum xs f ^^ sum xs g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change ((f a ^^ g a) ^^ sum rest (fun a => f a ^^ g a)) =
      ((f a ^^ sum rest f) ^^ (g a ^^ sum rest g))
    rw [ih]
    simp only [Bool.xor_assoc, Bool.xor_left_comm]

private theorem sum_and (xs : List α) (b : Bool) (f : α → Bool) :
    (b && sum xs f) = sum xs (fun a => b && f a) := by
  cases b <;> simp

private theorem sum_one_term {xs : List α} (nd : xs.Nodup) {p : α} (hp : p ∈ xs)
    (f : α → Bool) (zero : ∀ q ∈ xs, q ≠ p → f q = false) : sum xs f = f p := by
  induction xs with
  | nil => cases hp
  | cons a rest ih =>
    obtain ⟨outside, nrest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hp with rfl | hrest
    · have hSum : sum rest f = false :=
        (sum_congr (fun q hq => zero q (.tail _ hq) (fun e => outside (e ▸ hq)))).trans (sum_zero _)
      change (f p ^^ sum rest f) = f p
      simp [hSum]
    · have ne : a ≠ p := fun e => outside (e.symm ▸ hrest)
      change (f a ^^ sum rest f) = f p
      rw [zero a (.head _) ne, ih nrest hrest (fun q hq hne => zero q (.tail _ hq) hne)]
      exact Bool.false_xor _

private theorem squareSum_zero (xs : List α) (f : α → α → Bool)
    (diag : ∀ a, f a a = false) (symm : ∀ a b, f a b = f b a) :
    sum xs (fun a => sum xs (f a)) = false := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change ((f a a ^^ sum rest (f a)) ^^
      sum rest (fun b => f b a ^^ sum rest (f b))) = false
    rw [diag, sum_xor, ih]
    have eq : sum rest (fun b => f b a) = sum rest (f a) :=
      sum_congr (fun b _ => symm b a)
    simp [eq]

private def term (free : Bits n) (u : Cochain n) (bits : Bits n) (i : Fin n) : Bool :=
  (bits i && free i) && u (set bits i false)

/-- The coefficient of an output state sums over its legal incoming edges. -/
def differential (free : Bits n) (u : Cochain n) : Cochain n :=
  fun bits => sum (List.finRange n) (term free u bits)

theorem differential_apply (free : Bits n) (u : Cochain n) (bits : Bits n) :
    differential free u bits =
      (List.finRange n).foldr
        (fun i acc => (((bits i && free i) && u (set bits i false)) ^^ acc)) false :=
  rfl

/-- The reverse edge in coordinate p. -/
def contraction (p : Fin n) (u : Cochain n) : Cochain n :=
  fun bits => !bits p && u (set bits p true)

theorem differential_squared (free : Bits n) (u : Cochain n) :
    differential free (differential free u) = fun _ => false := by
  funext bits
  let f (i j : Fin n) :=
    (bits i && free i) && term free u (set bits i false) j
  have asSquare : differential free (differential free u) bits =
      sum (List.finRange n) (fun i => sum (List.finRange n) (f i)) := by
    apply sum_congr
    intro i _
    exact sum_and _ _ _
  rw [asSquare]
  apply squareSum_zero
  · intro i
    simp [f, term]
  · intro i j
    by_cases ne : i = j
    · subst j
      rfl
    · simp only [f, term, set_other _ _ ne, set_other _ _ (Ne.symm ne),
        set_comm _ ne, Bool.and_assoc]
      cases bits i <;> cases bits j <;> cases free i <;> cases free j <;> simp

/-- The anticommutator of the differential and the reverse edge is
the identity whenever the chosen coordinate is free. -/
theorem differential_contraction (free : Bits n) (p : Fin n) (hp : free p = true)
    (u : Cochain n) (bits : Bits n) :
    (differential free (contraction p u) bits ^^ contraction p (differential free u) bits) = u bits := by
  cases hb : bits p
  · have eq : (differential free (contraction p u) bits ^^ contraction p (differential free u) bits) =
        sum (List.finRange n) (fun i =>
          term free (contraction p u) bits i ^^ term free u (set bits p true) i) := by
      simp [differential, contraction, hb, sum_xor]
    rw [eq, sum_one_term (List.nodup_finRange _) (by simp : p ∈ List.finRange n)]
    · have h : set (set bits p true) p false = bits := by
        rw [← hb]
        exact set_restore bits p true
      simp [term, contraction, hb, hp, h]
    · intro i _ ne
      simp only [term, contraction, set_other _ _ ne, set_other _ _ (Ne.symm ne),
        set_comm _ ne, hb, Bool.not_false, Bool.true_and, Bool.xor_self]
  · have eq : (differential free (contraction p u) bits ^^ contraction p (differential free u) bits) =
        sum (List.finRange n) (term free (contraction p u) bits) := by
      simp [differential, contraction, hb]
    rw [eq, sum_one_term (List.nodup_finRange _) (by simp : p ∈ List.finRange n)]
    · have h : set (set bits p false) p true = bits := by
        rw [← hb]
        exact set_restore bits p false
      simp [term, contraction, hb, hp, h]
    · intro i _ ne
      simp [term, contraction, set_other _ _ (Ne.symm ne), hb]

/-- Every cycle is a boundary in a sector with a free coordinate. -/
theorem cycle_is_boundary (free : Bits n) (p : Fin n) (hp : free p = true)
    {u : Cochain n} (cycle : differential free u = fun _ => false) :
    differential free (contraction p u) = u := by
  funext bits
  have h := differential_contraction free p hp u bits
  rwa [cycle, show contraction p (fun _ => false) bits = false by simp [contraction],
    Bool.xor_false] at h


def Supported (legal : Bits n → Prop) (u : Cochain n) : Prop :=
  ∀ bits, ¬legal bits → u bits = false

theorem differential_supported (free : Bits n) {legal : Bits n → Prop}
    (stable : ∀ bits i b, free i = true → (legal (set bits i b) ↔ legal bits))
    {u : Cochain n} (support : Supported legal u) :
    Supported legal (differential free u) := by
  intro bits illegal
  unfold differential
  rw [sum_congr (g := fun _ => false), sum_zero]
  intro i _
  cases hf : free i
  · simp [term,hf]
  · have off : ¬legal (set bits i false) := fun h =>
      illegal ((stable bits i false hf).mp h)
    simp [term, hf, support _ off]

theorem contraction_supported (free : Bits n) {legal : Bits n → Prop}
    (stable : ∀ bits i b, free i = true → (legal (set bits i b) ↔ legal bits))
    (p : Fin n) (hp : free p = true)
    {u : Cochain n} (support : Supported legal u) :
    Supported legal (contraction p u) := by
  intro bits illegal
  have off : ¬legal (set bits p true) := fun h =>
    illegal ((stable bits p true hp).mp h)
  simp [contraction, support _ off]

@[simp] theorem differential_zero (free : Bits n) :
    differential free (fun _ => false) = fun _ => false := by
  funext bits
  unfold differential
  rw [sum_congr (g := fun _ => false), sum_zero]
  intro i _
  simp [term]

theorem differential_xor (free : Bits n) (u v : Cochain n) :
    differential free (fun bits => u bits ^^ v bits) =
      fun bits => differential free u bits ^^ differential free v bits := by
  funext bits
  unfold differential
  rw [← sum_xor]
  apply sum_congr
  intro i _
  exact Bool.and_xor_distrib_left _ _ _

theorem differential_of_no_free (free : Bits n) (empty : ∀ i, free i = false) (u : Cochain n) :
    differential free u = fun _ => false := by
  funext bits
  unfold differential
  rw [sum_congr (g := fun _ => false), sum_zero]
  intro i _
  simp [term,empty i]

end Jones.Khovanov.BooleanCube
