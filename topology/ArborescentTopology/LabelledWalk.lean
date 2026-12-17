import ArborescentTopology.ProjectionGenerators
import ArborescentTopology.RankImports

/-!
# Paths labelled by elements of the factors of a free product
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

namespace Folding

/-- Each edge is traversable in either direction. A colour records
which factor contains its label. -/
structure Edge (F : Bool → Type) [∀ i, Group (F i)] where
  src : ℕ
  dst : ℕ
  color : Bool
  label : CoprodI F
  belongs : label ∈ (of (M := F) (i := color)).range

inductive Walk (E : List (Edge F)) : ℕ → CoprodI F → ℕ → Prop
  | start (a) : Walk E a 1 a
  | step {e} (m : e ∈ E) : Walk E e.src e.label e.dst
  | join {a b c x y} (l : Walk E a x b) (r : Walk E b y c) : Walk E a (x*y) c
  | back {a b x} (l : Walk E a x b) : Walk E b x⁻¹ a

variable {E D : List (Edge F)} {a b c o : ℕ}

theorem Walk.mono (h : Walk E a x b) (m : E ⊆ D) : Walk D a x b := by
  induction h with
  | start => exact .start _
  | step l => exact .step (m l)
  | join _ _ l r => exact .join l r
  | back _ l => exact .back l

def shade (E : List (Edge F)) (i : Bool) := E.filter (fun e => e.color == i)

theorem shade_iff {e : Edge F} : e ∈ shade E i ↔ e ∈ E ∧ e.color = i := by
  simp [shade]

theorem shade_subset (E : List (Edge F)) (i) : shade E i ⊆ E :=
  fun _ m => (shade_iff.mp m).1

def loops (E : List (Edge F)) (o : ℕ) : Subgroup (CoprodI F) where
  carrier := {x | Walk E o x o}
  one_mem' := .start _
  mul_mem' := .join
  inv_mem' := .back

/-- Changing the chosen vertices and their local coordinates. -/
theorem Walk.change (h : Walk E a x b) (f : ℕ → ℕ) (g : ℕ → CoprodI F)
    (u : ∀ e ∈ E, Walk D (f e.src) ((g e.src)⁻¹ * e.label * g e.dst) (f e.dst)) :
    Walk D (f a) ((g a)⁻¹ * x * g b) (f b) := by
  induction h with
  | start => rw [mul_one,inv_mul_cancel];exact .start _
  | step l => exact u _ l
  | join _ _ l r => simpa [mul_assoc] using l.join r
  | back _ l => simpa [mul_assoc] using l.back

theorem Walk.transfer (h : Walk E a x b) (f : ℕ → ℕ)
    (u : ∀ e ∈ E, Walk D (f e.src) e.label (f e.dst)) : Walk D (f a) x (f b) := by
  induction h with
  | start => exact .start _
  | step l => exact u _ l
  | join _ _ l r => exact l.join r
  | back _ l => exact l.back

theorem Walk.keeps (h : Walk E a x b) (P : ℕ → Prop)
    (u : ∀ e ∈ E, P e.src ↔ P e.dst) : P a ↔ P b := by
  induction h with
  | start => rfl
  | step l => exact u _ l
  | join _ _ l r => exact l.trans r
  | back _ l => exact l.symm

def Stable (E : List (Edge F)) :=
  ∀ i a b, Walk (shade E i) a 1 b → a = b

def Full (E : List (Edge F)) (o : ℕ) := ∀ x, Walk E o x o

end Folding

end Jones.Arborescent.Pillow.Geometry.Reduced
