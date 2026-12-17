import ArborescentTopology.GenericSamples

/-!
# Decomposing changes of mesh data into controlled moves of one vertex
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} [NeZero N] {z : Source} {s r b a : ℝ} {i j : Index N}

def covered (U : Index N → Set Space) (P : Index N → Space) :=
  ∀ (i : Index N) (k : ℤ), -1 ≤ k → k ≤ 1 → P (add i k) ∈ U i

def StepAt (n : ℕ) (i : Index N) (P Q : Index N → Space) :=
  Generic P ∧ Generic Q ∧ Apart (P i) (Q i) ∧ (∀ j, j ≠ i → P j = Q j) ∧
  ∃ (C : Index N → Space) (ρ : ℝ), 0 < ρ ∧
    let U j := Metric.ball (C j) ρ
    covered U P ∧ covered U Q ∧ Shells U i (C i) ρ n 1 (1/2)

inductive Steps (n : ℕ) : (Index N → Space) → (Index N → Space) → Prop
  | start {P} : Generic P → Steps n P P
  | change {P Q i} : StepAt n i P Q → Steps n P Q
  | flip {P Q} : Steps n P Q → Steps n Q P
  | append {P Q R} : Steps n P Q → Steps n Q R → Steps n P R

variable {P Q R : Index N → Space} {F : I → Source → Space} {δ ε ρ : ℝ} {n : ℕ}
    {U : Index N → Set Space} {C : Index N → Space}

omit [NeZero N] in
theorem covered.mix (p : covered U P) (q : covered U Q) (w : Set (Index N)) :
    covered U (Mix P Q w) := by
  intro i k a b
  unfold Mix
  split
  · exact q _ _ a b
  exact p _ _ a b

omit [NeZero N] in
theorem covered.center (p : covered U P) (i) : P i ∈ U i := by
  simpa only [index_zero] using p i 0 (by decide) (by decide)

theorem displaced_steps (p : Generic P) (q : Generic Q) (w : Displaced P Q)
    (t : 0 < ρ) (u : covered (fun j => Metric.ball (C j) ρ) P)
    (v : covered (fun j => Metric.ball (C j) ρ) Q)
    (h : ∀ i, Shells (fun j => Metric.ball (C j) ρ) i (C i) ρ n 1 (1/2)) :
    Steps n P Q := by
  have a (s : Set (Index N)) (f : s.Finite) : Steps n P (Mix P Q s) := by
    induction s,f using Set.Finite.induction_on with
    | empty => rw [show Mix P Q ∅ = P by ext1; simp [Mix]];exact .start p
    | @insert i s j _ ih =>
      refine .append ih (.change (i := i) ⟨mix_generic p q w _,mix_generic p q w _,?_,?_,
        C,ρ,t,u.mix v _,u.mix v _,h i⟩)
      · simpa [Mix,j] using w i i
      intro k y
      simp [Mix,y]
  simpa only [show Mix P Q univ = Q by ext1; simp [Mix]] using a _ finite_univ

def Samples (G : Source → Space) (ε : ℝ) (P : Index N → Space) :=
  Generic P ∧ ∀ i, P i ∈ Metric.ball (G (loc i)) ε

theorem samples_exist (G : Source → Space) (t : 0 < ε) (N : ℕ) [NeZero N] :
    ∃ P : Index N → Space, Samples G ε P := by
  obtain ⟨P,p,q,_⟩ := generic_avoid (G ∘ loc (N:=N)) t finite_empty
  exact ⟨P,p,q⟩

omit [NeZero N] in
theorem Controlled.covers (h : Controlled F n r δ ε ρ N) {t u : I}
    (a : dist t u ≤ δ) (p : Samples (F u) ε P) : covered (tubeAt F t ρ) P := by
  intro i k l m
  exact (h t i).2 u u a a i k k l m l m _ (p.2 _) _ (p.2 _) left_mem_uIcc

theorem Controlled.steps (h : Controlled F n 1 δ ε ρ N) (b : 0 < ε) (w : 0 < ρ)
    {t u : I} (a : dist t u ≤ δ) (p : Samples (F t) ε P) (q : Samples (F u) ε Q) :
    Steps n P Q := by
  obtain ⟨R,j,k,l,m⟩ := fresh (F t ∘ loc) P Q b
  have d : dist t t ≤ δ := (dist_self _).trans_le (dist_nonneg.trans a)
  have f := h.covers d (show Samples (F t) ε R from ⟨j,k⟩)
  have g (i) := (h t i).1
  exact .append (displaced_steps p.1 j l w (h.covers d p) f g)
    (.flip (displaced_steps q.1 j m w (h.covers a q) f g))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
