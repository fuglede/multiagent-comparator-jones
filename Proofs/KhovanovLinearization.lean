import Proofs.KhovanovPivot
import Init.Data.List.Count

/-!
# Linear extension of a list differential over F₂

Output multiplicities are taken modulo two. The square-zero certificate
on basis elements gives square zero on every vector.
-/

namespace Jones.Khovanov.Linearization

open Pivot

def sum (xs : List α) (f : α → Bool) : Bool :=
  xs.foldr (fun a z => f a ^^ z) false

@[simp] theorem sum_nil (f : α → Bool) : sum [] f = false := rfl
@[simp] theorem sum_cons (a : α) (xs : List α) (f : α → Bool) :
    sum (a :: xs) f = (f a ^^ sum xs f) := rfl

theorem sum_congr {l : List α} {f g : α → Bool} (agree : ∀ a ∈ l, f a = g a) :
    sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [sum_cons, sum_cons, agree a List.mem_cons_self,
      ih (fun x hx => agree x (List.mem_cons_of_mem _ hx))]

theorem sum_map_eq (xs : List α) (g : α → β) (f : β → Bool) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs <;> simp_all

theorem sum_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → Bool) : sum xs f = sum ys f :=
  perm.foldr_eq' (fun a _ b _ c => Bool.xor_left_comm (f b) (f a) c) false

@[simp] theorem sum_false (xs : List α) : sum xs (fun _ => false) = false := by
  induction xs <;> simp_all

theorem sum_append (xs ys : List α) (f : α → Bool) :
    sum (xs ++ ys) f = (sum xs f ^^ sum ys f) := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.cons_append, sum_cons, ih, Bool.xor_assoc]

theorem sum_flatMap (xs : List α) (g : α → List β) (f : β → Bool) :
    sum (xs.flatMap g) f = sum xs (fun x => sum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => rw [List.flatMap_cons, sum_append, ih, sum_cons]

theorem sum_map (xs : List α) (g : α → β) (f : β → Bool) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs <;> simp_all

theorem sum_filter (xs : List α) (p f : α → Bool) :
    sum (xs.filter p) f = sum xs (fun x => p x && f x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h, ih]

theorem sum_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → Bool) :
    sum xs f = sum ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Bool.xor_left_comm]
  | trans _ _ left right => exact left.trans right

theorem sum_xor (xs : List α) (f g : α → Bool) :
    sum xs (fun x => f x ^^ g x) = (sum xs f ^^ sum xs g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [ih, Bool.xor_left_comm]

theorem sum_and_right (xs : List α) (f : α → Bool) (a : Bool) :
    sum xs (fun x => f x && a) = (sum xs f && a) := by
  cases a <;> simp

theorem sum_and_left (xs : List α) (f : α → Bool) (a : Bool) :
    sum xs (fun x => a && f x) = (a && sum xs f) := by
  cases a <;> simp

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Bool) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [sum_cons, ih, ← sum_xor]

def coefficient [BEq α] (xs : List α) (t : α) : Bool :=
  sum xs (· == t)

theorem coefficient_count [BEq α] (xs : List α) (t : α) :
    coefficient xs t = (xs.count t % 2 == 1) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change ((a == t) ^^ coefficient rest t) = _
    rw [ih, List.count_cons]
    cases a == t
    · simp
    · have hParity : (rest.count t + 1) % 2 = 1 ↔ ¬rest.count t % 2 = 1 := by omega
      apply Bool.eq_iff_iff.mpr
      simpa using hParity.symm

private theorem sum_delta_of_not_mem [BEq α] [LawfulBEq α] (xs : List α) (s : α)
    (miss : s ∉ xs) (f : α → Bool) : sum xs (fun x => (s == x) && f x) = false := by
  have none : ∀ a ∈ xs, ((s == a) && f a) = false := by
    intro a ha
    have ne : s ≠ a := fun e => miss (e ▸ ha)
    have cmp : (s == a) = false := Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h))
    simp [cmp]
  rw [sum_congr none, sum_false]

/-- Summing a Kronecker delta times `f` over a duplicate-free list evaluates `f`. -/
theorem sum_delta [BEq α] [LawfulBEq α] (xs : List α) (nd : xs.Nodup)
    (s : α) (member : s ∈ xs) (f : α → Bool) :
    sum xs (fun x => (s == x) && f x) = f s := by
  induction xs with
  | nil => simp at member
  | cons a rest ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp member with rfl | hr
    · rw [sum_cons, sum_delta_of_not_mem rest _ hne]
      simp
    · have ne : s ≠ a := fun e => hne (e ▸ hr)
      have cmp : (s == a) = false := Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h))
      simp [cmp, ih hn hr]

theorem sum_decide_eq (xs : List α) (nd : xs.Nodup) (s : α) (member : s ∈ xs) (f : α → Bool) :
    letI := Classical.propDecidable
    sum xs (fun x => decide (s = x) && f x) = f s := by
  classical
  letI : BEq α := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq α := {
    rfl := by intro a; exact decide_eq_true (Eq.refl a)
    eq_of_beq := of_decide_eq_true }
  exact sum_delta xs nd s member f

theorem sum_coefficient [BEq α] [LawfulBEq α] (basis : List α) (nd : basis.Nodup)
    (complete : ∀ x, x ∈ basis) (xs : List α) (f : α → Bool) :
    sum basis (fun x => coefficient xs x && f x) = sum xs f := by
  induction xs with
  | nil => simp [coefficient]
  | cons a rest ih =>
    have step : ∀ x : α, (coefficient (a :: rest) x && f x) =
        (((a == x) && f x) ^^ (coefficient rest x && f x)) :=
      fun x => Bool.and_xor_distrib_right (a == x) (coefficient rest x) (f x)
    rw [sum_congr (fun x _ => step x), sum_xor, sum_delta basis nd a (complete a), ih, sum_cons]

def extend [BEq α] (basis : List α) (images : α → List α) (u : Vector α) : Vector α :=
  fun target => sum basis (fun source => u source && coefficient (images source) target)

theorem extend_zero [BEq α] (basis : List α) (images : α → List α) :
    extend basis images zero = zero := by
  funext t
  exact sum_false basis

theorem extend_add [BEq α] (basis : List α) (images : α → List α) (u v : Vector α) :
    extend basis images (add u v) = add (extend basis images u) (extend basis images v) := by
  funext t
  simp only [extend, add, Bool.and_xor_distrib_right, sum_xor]

theorem extend_square [BEq α] [LawfulBEq α] (basis : List α) (nd : basis.Nodup)
    (complete : ∀ x, x ∈ basis) (images : α → List α)
    (sq : ∀ s t, ((images s).flatMap images).count t % 2 = 0)
    (v : Vector α) : extend basis images (extend basis images v) = zero := by
  funext target
  unfold extend
  calc
    _ = sum basis (fun t => sum basis (fun s =>
        v s && coefficient (images s) t && coefficient (images t) target)) := by
      apply sum_congr
      intro t _
      exact (sum_and_right basis _ _).symm
    _ = sum basis (fun s => sum basis (fun t =>
        v s && (coefficient (images s) t && coefficient (images t) target))) := by
      rw [sum_swap]
      apply sum_congr
      intro s _
      apply sum_congr
      intro t _
      exact Bool.and_assoc _ _ _
    _ = sum basis (fun s => v s && coefficient ((images s).flatMap images) target) := by
      apply sum_congr
      intro s _
      rw [sum_and_left, sum_coefficient basis nd complete, coefficient, sum_flatMap]
      rfl
    _ = zero target := by
      simp [coefficient_count, sq, zero]

/-- A square-zero list differential gives a linear complex over F₂. -/
def complex [BEq α] [LawfulBEq α] (basis : List α) (nd : basis.Nodup)
    (complete : ∀ x, x ∈ basis) (images : α → List α)
    (sq : ∀ s t, ((images s).flatMap images).count t % 2 = 0) : Complex α where
  d := extend basis images
  map_zero := extend_zero basis images
  map_add := extend_add basis images
  square_zero := extend_square basis nd complete images sq

theorem extend_basis [BEq α] [LawfulBEq α] [DecidableEq α]
    (nodes : List α) (nd : nodes.Nodup) (complete : ∀ x, x ∈ nodes)
    (images : α → List α) (s t : α) :
    extend nodes images (basis s) t = coefficient (images s) t := by
  unfold extend
  have h (x : α) : basis s x = (s == x) := by
    apply Bool.eq_iff_iff.mpr
    simp [basis]
  simp only [h]
  exact sum_delta nodes nd s (complete s) (fun x => coefficient (images x) t)

theorem extend_supported [BEq α] [LawfulBEq α] (nodes : List α) (images : α → List α)
    (degree : α → γ) (next : γ → γ)
    (shift : ∀ {s t}, t ∈ images s → degree t = next (degree s))
    {q : γ} {v : Vector α} (supported : supportedIn degree q v) :
    supportedIn degree (next q) (extend nodes images v) := by
  intro t ht
  unfold extend
  have every (s : α) : (v s && coefficient (images s) t) = false := by
    by_cases h : degree s = q
    · have hAbsent : t ∉ images s := fun hit => ht ((shift hit).trans (congrArg next h))
      rw [coefficient_count, List.count_eq_zero_of_not_mem hAbsent]
      simp
    · simp [supported s h]
  rw [sum_congr (fun s _ => every s), sum_false]

end Jones.Khovanov.Linearization
