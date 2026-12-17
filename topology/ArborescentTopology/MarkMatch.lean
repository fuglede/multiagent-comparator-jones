import ArborescentTopology.MarkCapture

/-!
# A local test for identifying the full signed reading of a mesh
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

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

variable [NeZero N] {x : α}

structure Faithful (D : Plan α) (s : ℝ) (P : Index N → Space) : Prop where
  cover : ∀ i j, Hit P i j → ∃ x, Captures D s x i j
  read : ∀ x i j, Captures D s x i j → Hit P i j ∧
    D.positive x = forward P (i,j) ∧ D.signAt x = signs P (i,j)

theorem Faithful.bijection (h : Faithful D s P) (w : Misses D.atMark N s)
    (t : Room D.atMark (width N)) :
    ∃ e : α ≃ Cross P univ, ∀ x, Captures D s x (e x).val.1 (e x).val.2 := by
  choose i j u using w.captures
  let f : α → Cross P univ :=
    fun x => ⟨(i x,j x),trivial,trivial,(h.read x _ _ (u x)).1⟩
  have v : Function.Injective f := by
    intro x y g
    have d : i x = i y := congrArg (fun z : Cross P univ => z.val.1) g
    have a := (u x).1.arc
    rw [d] at a
    exact (Prod.mk.inj (t.separate D.inj a (u y).1.arc)).1
  have p : Function.Surjective f := by
    intro y
    obtain ⟨x,a⟩ := h.cover _ _ y.prop.2.2
    exact ⟨x,Subtype.ext (Prod.ext ((u x).unique a).1 ((u x).unique a).2)⟩
  exact ⟨Equiv.ofBijective f ⟨v,p⟩,u⟩

theorem Faithful.matches (h : Faithful D s P) (w : Misses D.atMark N s)
    (t : Room D.atMark (2*width N)) (u : s ∈ Ioo (0:ℝ) (width N)) :
    ∃ e : α ≃ Cross P univ, Matches D P e := by
  obtain ⟨e,g⟩ := h.bijection w (t.mono (by linarith [width_pos N]))
  refine ⟨e,⟨t.preserves D.inj ?_,fun x => (h.read _ _ _ (g x)).2.1,
    fun x => (h.read _ _ _ (g x)).2.2⟩⟩
  rintro ⟨x,b⟩
  exact (g x).visitAt (e x).prop.2.2 u b

theorem Faithful.together [Fintype α] (h : Faithful D s P) (w : Misses D.atMark N s)
    (t : Room D.atMark (2*width N)) (u : s ∈ Ioo (0:ℝ) (width N)) (v : 1 < N)
    (p : Generic P) : Together D.pair (diagram v p) := by
  obtain ⟨e,d⟩ := h.matches w t u
  exact d.together v p

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
