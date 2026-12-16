import ArborescentTopology.KnottedCap

/-!
# Crossing budgets with one distinguished tangle left outside the count
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Three Redraw

/-- A closed diagram with a distinguished input T. Its complement D
has an open drawing of cost n. T can occur on either side of D. -/
def Outside (T : Set Ball) (S : Set Model) (n : ℤ) :=
  ∃ D i, Collared D ∧ Draws D n ∧ Ambient S (capClose (attach i T D))

/-- The parameter q counts distinguished inputs. We will apply the
first clause to closed drawings and the second to a single input.
A sum adds these indices without duplicating an input. -/
def Done (T : Set Ball) (S : Set Model) (n : ℤ) (q : ℕ) :=
  (q = 0 → ClosedDraw S n) ∧ (q = 1 → Outside T S n)

structure Budget (T A : Set Ball) (n : ℤ) (q : ℕ) : Prop where
  collar : Collared A
  ordinary : q = 0 → Draws A n
  outside : q = 1 → ∀ {B m}, Collared B → Draws B m → Outside T (numerator A B) (n+m)

variable {T A B C J : Set Ball} {S R : Set Model} {n m : ℤ} {q r : ℕ}

theorem Outside.pre (h : Outside T R n) (e : Ambient S R) : Outside T S n := by
  obtain ⟨D,i,d,w,f⟩ := h
  exact ⟨D,i,d,w,e.trans f⟩

theorem Done.pre (h : Done T R n q) (e : Ambient S R) : Done T S n q :=
  ⟨fun a => (h.1 a).pre e, fun a => (h.2 a).pre e⟩

theorem Budget.plain (a : Collared A) (d : Draws A n) : Budget T A n 0 :=
  ⟨a, fun _ => d, fun h => (Nat.zero_ne_one h).elim⟩

theorem Budget.move (a : Budget T A n q) (b : Collared B) (h : Relative B A) :
    Budget T B n q :=
  ⟨b, fun t => (a.ordinary t).move h, fun t _ _ c d =>
    (a.outside t c d).pre (numerator_relative h (.refl _))⟩

theorem Budget.close (a : Budget T A n q) (b : Budget T B m r) :
    Done T (numerator A B) (n+m) (q+r) := by
  constructor
  · intro h
    exact (a.ordinary (by omega)).close (b.ordinary (by omega))
  intro h
  by_cases t : q = 1
  · exact a.outside t b.collar (b.ordinary (by omega))
  rw [add_comm n m]
  exact (b.outside (by omega) a.collar (a.ordinary (by omega))).pre (numerator_swap A B)

theorem Budget.sum (a : Budget T A n q) (b : Budget T B m r) :
    Budget T (join A B) (n+m) (q+r) := by
  refine ⟨a.collar.sum b.collar, fun h =>
    (a.ordinary (by omega)).sum (b.ordinary (by omega)), ?_⟩
  intro h C l c v
  by_cases t : q = 1
  · rw [add_assoc]
    exact (a.outside t (b.collar.sum c) ((b.ordinary (by omega)).sum v)).pre (associate _ _ _)
  rw [show n+m+l=m+(l+n) by omega]
  exact (b.outside (by omega) (c.sum a.collar) (v.sum (a.ordinary (by omega)))).pre
    ((SumBall.cycle ..).trans (associate ..))

theorem reverse_word (w : M.Word) : ∃ v : M.Word, v.val = w.val.adj ∧ v.cost = w.cost := by
  induction w with
  | empty => exact ⟨.empty,rfl,rfl⟩
  | S => exact ⟨.S,rfl,rfl⟩
  | T => exact ⟨.T,rfl,rfl⟩
  | rev w ih =>
    obtain ⟨v,e,h⟩ := ih
    exact ⟨.rev v, by rw [M.Word.val, e]; rfl, h⟩
  | cat w u ih jh =>
    obtain ⟨v,e,h⟩ := ih
    obtain ⟨z,f,k⟩ := jh
    exact ⟨.cat z v, by rw [M.Word.val, M.Word.val, Raw.reverse_mul, e, f],
      by rw [M.Word.cost, M.Word.cost, k, h, add_comm]⟩

theorem Budget.word (a : Budget T A n q) (w : M.Word) (k : V) :
    Budget T (action w.val k A) (n+w.cost) q := by
  refine ⟨a.collar.marking _ _ w.unimodular, fun h => (a.ordinary h).word w k, ?_⟩
  intro h B l b d
  let g : M.Marking := ⟨w.val, k⟩
  obtain ⟨v,e,p⟩ := reverse_word w
  have y : v.val = (opposite g).linearPart := e.trans (opposite_part g).symm
  have f := a.outside h (b.marking _ (opposite g).offset v.unimodular)
    (d.word v (opposite g).offset)
  rw [p, y, show n + (l+w.cost) = n+w.cost+l by omega] at f
  exact f.pre (transfer A B g w.unimodular)

theorem Budget.shift (a : Budget T A n q) (k : V) : Budget T (action M.one k A) n q := by
  have e := a.word .empty k
  change Budget _ (action M.one k A) (n + (0:ℕ)) q at e
  simpa only [Nat.cast_zero, add_zero] using e

theorem Budget.attach (a : Budget T A n q) (b : Budget T B m r) (i : Bool) :
    Budget T (Insertion.attach i A B) (n+m) (q+r) := by
  cases i
  · rw [add_comm n m, add_comm q r]
    exact b.sum a
  exact a.sum b

end Jones.Arborescent.Pillow.Geometry.Insertion
