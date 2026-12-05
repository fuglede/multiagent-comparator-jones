import Proofs.FourStrandTrace
import Proofs.ArtinWord

/-!
# The four-strand Burau kernel and Bigelow's commutator

In the two-dimensional quotient the full twist on the first three
strands is scalar. Commuting a reduced Burau kernel word with this
twist therefore produces a word acting trivially on both blocks.
-/

namespace Jones.TL₄

open Lean.Grind
open ArtinWord (inverseWord)

variable {K : Type} [CommRing K]

/-- The full twist on the first three strands, regarded as a four-strand word. -/
def firstThreeTwist : BraidWord 3 :=
  [⟨0, .positive⟩, ⟨1, .positive⟩, ⟨0, .positive⟩,
    ⟨1, .positive⟩, ⟨0, .positive⟩, ⟨1, .positive⟩]

/-- The commutator of the first-three-strand full twist with a braid word. -/
def twistCommutator (w : BraidWord 3) : BraidWord 3 :=
  firstThreeTwist ++ w ++ inverseWord firstThreeTwist ++ inverseWord w

private theorem flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl

theorem burauWord_append (t ti : K) (u v : BraidWord 3) (x : Column3 K) :
    burauWord t ti (u ++ v) x = burauWord t ti u (burauWord t ti v x) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, burauWord, ih]

theorem foldedBurauWord_append (t ti : K) (u v : BraidWord 3) (x : Column2 K) :
    foldedBurauWord t ti (u ++ v) x = foldedBurauWord t ti u (foldedBurauWord t ti v x) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, foldedBurauWord, ih]

private theorem burauGenerator_cancel (t ti : K) (h : t * ti = 1) (c : Crossing 3) (x : Column3 K) :
    burauGenerator t ti ⟨c.index, c.sign.flip⟩ (burauGenerator t ti c x) = x := by
  obtain ⟨i, s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    cases s <;> simp [burauGenerator, Sign.flip] <;> grind

private theorem foldedBurauGenerator_cancel (t ti : K) (h : t * ti = 1) (c : Crossing 3)
    (x : Column2 K) :
    burauGenerator2 t ti (foldCrossing ⟨c.index, c.sign.flip⟩)
      (burauGenerator2 t ti (foldCrossing c) x) = x := by
  obtain ⟨i, s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> cases j <;> cases s <;>
    simp [burauGenerator2, foldCrossing, Sign.flip] <;> grind

theorem burauWord_inverse_left (t ti : K) (h : t * ti = 1) (w : BraidWord 3) (x : Column3 K) :
    burauWord t ti (inverseWord w) (burauWord t ti w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [inverseWord, burauWord_append, burauWord, burauWord, burauWord,
      burauGenerator_cancel t ti h, ih]

theorem burauWord_inverse_right (t ti : K) (h : t * ti = 1) (w : BraidWord 3) (x : Column3 K) :
    burauWord t ti w (burauWord t ti (inverseWord w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [inverseWord, burauWord_append, burauWord, burauWord, burauWord, ih]
    simpa only [flip_flip] using burauGenerator_cancel t ti h ⟨c.index, c.sign.flip⟩ x

theorem foldedBurauWord_inverse_right (t ti : K) (h : t * ti = 1) (w : BraidWord 3) (x : Column2 K) :
    foldedBurauWord t ti w (foldedBurauWord t ti (inverseWord w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [inverseWord, foldedBurauWord_append, foldedBurauWord, foldedBurauWord, foldedBurauWord, ih]
    simpa only [flip_flip] using foldedBurauGenerator_cancel t ti h ⟨c.index, c.sign.flip⟩ x

private theorem foldedBurauWord_scale (t ti a : K) (w : BraidWord 3) (x : Column2 K) :
    foldedBurauWord t ti w (fun j => a * x j) = fun j => a * foldedBurauWord t ti w x j := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [foldedBurauWord, ih]
    funext j
    by_cases zero : (foldCrossing c).index.val = 0 <;> cases s : (foldCrossing c).sign <;>
      cases j <;> simp [burauGenerator2, zero, s] <;> grind

/-- Under the folding map the three-strand full twist is the scalar `t³`. -/
theorem foldedBurauWord_twist (t ti : K) (x : Column2 K) :
    foldedBurauWord t ti firstThreeTwist x = fun j => t ^ 3 * x j := by
  funext j
  cases j <;> simp [firstThreeTwist, foldedBurauWord, foldCrossing, burauGenerator2] <;> grind

theorem foldedBurauWord_twistCommutator (t ti : K) (inv : t * ti = 1) (w : BraidWord 3)
    (x : Column2 K) :
    foldedBurauWord t ti (twistCommutator w) x = x := by
  have commute (u : Column2 K) :
      foldedBurauWord t ti firstThreeTwist (foldedBurauWord t ti w u) =
        foldedBurauWord t ti w (foldedBurauWord t ti firstThreeTwist u) := by
    rw [foldedBurauWord_twist, foldedBurauWord_twist, foldedBurauWord_scale]
  rw [twistCommutator, foldedBurauWord_append, foldedBurauWord_append, foldedBurauWord_append,
    commute, foldedBurauWord_inverse_right t ti inv, foldedBurauWord_inverse_right t ti inv]

theorem burauWord_twistCommutator (t ti : K) (inv : t * ti = 1) (w : BraidWord 3)
    (kernel : ∀ x, burauWord t ti w x = x) (x : Column3 K) :
    burauWord t ti (twistCommutator w) x = x := by
  have inverse (x : Column3 K) : burauWord t ti (inverseWord w) x = x := by
    have h := burauWord_inverse_left t ti inv w x
    rwa [kernel] at h
  rw [twistCommutator, burauWord_append, burauWord_append, burauWord_append,
    inverse, kernel, burauWord_inverse_right t ti inv]

end Jones.TL₄
