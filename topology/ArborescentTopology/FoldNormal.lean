import ArborescentTopology.FoldWalk

/-!
# Normal forms for walks in a folded graph
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

namespace Folding

variable {E D : List (Edge F)} {a b c o : ℕ}

/-- A syllable is a whole path of one colour. Consecutive syllables
in a normal path have distinct colours. -/
inductive Normal (E : List (Edge F)) : ℕ → CoprodI F → ℕ → Prop
  | start (a : ℕ) : Normal E a 1 a
  | push {a b c : ℕ} {i : Bool} {u : F i} {y : CoprodI F} (p : u ≠ 1) (r : Walk (shade E i) a (of u) b)
      (q : Normal E b y c) (d : y = 1 ∨ ∃ j k, i ≠ j ∧ Runs j k y) :
      Normal E a (of u * y) c

theorem Normal.head {u : F i} (p : u ≠ 1)
    (d : y = 1 ∨ ∃ j k, i ≠ j ∧ Runs j k y) : ∃ k, Runs i k (of u * y) := by
  rcases d with rfl|⟨j,k,h,t⟩
  · rw [mul_one];exact ⟨_,(singleton p).1⟩
  exact ⟨_,(singleton p).1.glue t h⟩

theorem Normal.one (h : Normal E a x b) (e : x = 1) : a = b := by
  cases h with
  | start => rfl
  | push p _ _ d =>
    obtain ⟨_,t⟩ := Normal.head p d
    exact (t.ne e).elim

theorem Normal.prepend (s : Stable E) {u : F i} (h : Walk (shade E i) a (of u) b)
    (t : Normal E b y c) : Normal E a (of u * y) c := by
  by_cases d : u = 1
  · rw [d,map_one] at h ⊢
    rw [s _ _ _ h,one_mul]
    exact t
  cases t with
  | start => exact .push d h (.start _) (.inl rfl)
  | @push _ m _ j v w p r q f =>
    by_cases k : i = j
    · subst j
      have a := h.join r
      rw [← map_mul] at a
      rw [← mul_assoc,← map_mul]
      by_cases z : u * v = 1
      · rw [z,map_one] at a ⊢
        rw [s _ _ _ a,one_mul]
        exact q
      exact .push z a q f
    obtain ⟨_,g⟩ := Normal.head p f
    exact .push d h (.push p r q f) (.inr ⟨_,_,k,g⟩)

def Leads (E : List (Edge F)) (a : ℕ) (x : CoprodI F) (b : ℕ) :=
  ∀ {y c}, Normal E b y c → Normal E a (x*y) c

theorem Leads.join (l : Leads E a x b) (r : Leads E b y c) : Leads E a (x*y) c := by
  intro z d h
  rw [mul_assoc]
  exact l (r h)

theorem Walk.leads (s : Stable E) (p : Walk E a x b) :
    Leads E a x b ∧ Leads E b x⁻¹ a := by
  induction p with
  | start =>
    rw [inv_one]
    exact ⟨fun h => by rw [one_mul];exact h,fun h => by rw [one_mul];exact h⟩
  | @step e m =>
    have w : Walk (shade E e.color) e.src e.label e.dst :=
      .step (shade_iff.mpr ⟨m,rfl⟩)
    obtain ⟨g,t⟩ := e.belongs
    rw [← t] at w ⊢
    have v := w.back
    rw [← map_inv] at v ⊢
    exact ⟨fun h => Normal.prepend s w h,fun h => Normal.prepend s v h⟩
  | join _ _ r t =>
    rw [mul_inv_rev]
    exact ⟨Leads.join r.1 t.1,Leads.join t.2 r.2⟩
  | back _ t => rw [inv_inv];exact t.symm

theorem Walk.normal (s : Stable E) (p : Walk E a x b) : Normal E a x b := by
  simpa only [mul_one] using (p.leads s).1 (.start b)

end Folding

end Jones.Arborescent.Pillow.Geometry.Reduced
