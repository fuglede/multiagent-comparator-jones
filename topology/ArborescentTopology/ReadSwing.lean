import ArborescentTopology.TwoPins

/-!
# Reading a single interchange with either initial order
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

structure Swing (f : I → Bool → Plane) (a b : ℝ) (j r : Bool) : Prop where
  lower : -1 ≤ a
  strict : a < b
  upper : b ≤ 1
  left : ∀ t, axisTime t = a → (f t (!j)).1 < (f t j).1
  right : ∀ t, axisTime t = b → (f t j).1 < (f t (!j)).1
  mid : ∀ t, a ≤ axisTime t → axisTime t ≤ b → (f t false).1 = (f t true).1 →
    (f t (!r)).2 < (f t r).2

def exchange (j : Bool) : Equiv.Perm Bool :=
  if j then Equiv.refl Bool else ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩

variable {N : Type} {p q : N → Plane} {g : I → N → Plane} {A : Tangle} {a b : ℝ}

theorem Span.reorder (h : Span g a b p q A) (e : Equiv.Perm N) :
    Span (Weave.reorder e g) a b (p ∘ e) (q ∘ e) A := by
  obtain ⟨t,f,c,k,rfl,rfl,rfl⟩ := h
  exact ⟨t,Weave.reorder e f,c,k.reorder e,rfl,rfl,by rw [reorder_open]⟩

theorem order_two {p : Bool → Plane} {j} (h : (p (!j)).1 < (p j).1) :
    SameOrder p (pins j) := by
  rintro (_|_) (_|_) n <;> try exact (n rfl).elim
  all_goals cases j <;> norm_num [Ordered,pins,sign] at h ⊢ <;> exact h

theorem vertical_two {p : Bool → Plane} {r : Bool}
    (h : (p false).1 = (p true).1 → (p (!r)).2 < (p r).2) :
    ∀ i j, i ≠ j → (p i).1 = (p j).1 →
      Ordered (p i).2 (p j).2 (rankTwo r i) (rankTwo r j) := by
  rintro (_|_) (_|_) n e <;> try exact (n rfl).elim
  all_goals
    specialize h (by first | exact e | exact e.symm)
    cases r <;> norm_num [Ordered,rankTwo,sign] at h ⊢ <;> exact h

theorem two_reference (v j : Bool) :
    let f := reorder (exchange j) (duo v)
    Moving f ∧ Priority (rankTwo (above v j)) f ∧ f 0 = pins j ∧
      f 1 = pins (!j) ∧ openBraid f = crossing v := by
  refine ⟨fun i => duo_moving v (exchange j i),?_,?_,?_,by rw [reorder_open,duo_crossing]⟩
  · have u : rankTwo (above v j) = rankTwo (!v) ∘ exchange j := by
      funext i
      cases j <;> cases v <;> cases i <;> norm_num [above,rankTwo,exchange,sign]
    rw [u]
    exact fun t _ _ n => duo_priority v t _ _ ((exchange j).injective.ne n)
  · rw [reorder,duo_start]
    funext i
    cases i <;> cases j <;> norm_num [exchange,pins,sign]
  rw [reorder,duo_end]
  funext i
  cases i <;> cases j <;> norm_num [exchange,pins,sign]

theorem Swing.two {f : I → Bool → Plane} {j} (v : Bool)
    (h : Swing f a b j (above v j)) (c : Moving f) :
    Span f a b (pins j) (pins (!j)) (openClass (crossing v)) := by
  obtain ⟨m,k,l,r,w⟩ := two_reference v j
  rw [← l,← r,← w]
  apply single_span h.lower h.strict h.upper c m (rankTwo_inj _) k
  · intro t e
    rw [l]
    exact order_two (h.left t e)
  · intro t e
    rw [r]
    exact order_two (by rw [Bool.not_not];exact h.right t e)
  exact fun t u d => vertical_two (h.mid t u d)

end Jones.Arborescent.Pillow.Geometry.Weave
