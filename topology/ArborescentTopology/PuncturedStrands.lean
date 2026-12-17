import ArborescentTopology.LabelCounts

/-!
# Smoothing by matching labels on the cut strands of an embedded knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

structure Strands (α : Type) (A : Set X) where
  run : α → Bool → I → X
  continuous : ∀ i b, Continuous (run i b)
  injective : ∀ i b, Function.Injective (run i b)
  lands : ∀ i b t, run i b t ∈ A
  hits : ∀ i b t j c, run i b t = run j c half → t = half ∧ i = j ∧ b = c

namespace Strands

variable (D : Strands α A) (E : Strands β B)

def cut : Set X := {x | x ∈ A ∧ ∀ i b, x ≠ D.run i b half}

theorem sub : D.cut ⊆ A := fun _ h => h.1

theorem on_cut {t : I} (h : t ≠ half) (i b) : D.run i b t ∈ D.cut :=
  ⟨D.lands i b t,fun j c e => h (D.hits _ _ _ j c e).1⟩

theorem off (i b) : D.run i b half ∉ D.cut := fun h => h.2 i b rfl

theorem tip (i b d) : D.run i b (bit d) ∈ D.cut := by
  apply D.on_cut
  intro e
  have t := congrArg Subtype.val e
  cases d <;> norm_num [bit,half] at t

/-- State true joins the two ends on the same side of the crossing
and false joins ends on opposite sides. -/
def mates (s : α → Bool) (f : X → Bool) :=
  ∀ i b d, f (D.run i b (bit d)) = f (D.run i (!b) (bit (if s i then d else !d)))

def rule (s : α → Bool) : Rule X where
  dom := D.cut
  allows f := ContinuousOn f D.cut ∧ D.mates s f
  congr h a := ⟨h.1.congr a.symm,fun i b d => (a (D.tip i b d)).symm.trans
    ((h.2 i b d).trans (a (D.tip i (!b) _)))⟩

def push {j : X → Y} (h : IsEmbedding j) : Strands α (j '' A) where
  run i b := j ∘ D.run i b
  continuous i b := h.continuous.comp (D.continuous i b)
  injective i b := h.injective.comp (D.injective i b)
  lands i b t := mem_image_of_mem j (D.lands i b t)
  hits _ _ _ _ _ e := D.hits _ _ _ _ _ (h.injective e)

theorem cut_push {j : X → Y} (h : IsEmbedding j) : (D.push h).cut = j '' D.cut := by
  ext
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,m⟩
    exact ⟨x,⟨hx,fun i b e => m i b (congrArg j e)⟩,rfl⟩
  rintro ⟨x,k,rfl⟩
  exact ⟨mem_image_of_mem _ k.1,fun i b e => k.2 i b (h.injective e)⟩

theorem rule_push {j : X → Y} (h : IsEmbedding j) (s) :
    (D.push h).rule s = (D.rule s).push j := by
  apply Rule.ext (D.cut_push h)
  intro f
  change ContinuousOn f (D.push h).cut ∧ D.mates s (f ∘ j) ↔ _
  rw [cut_push,h.isInducing.continuousOn_image_iff]
  rfl

def join (m : A ∩ B ⊆ D.cut ∩ E.cut) : Strands (α ⊕ β) (A ∪ B) where
  run := Sum.elim D.run E.run
  continuous := by rintro (i|i) b;exact D.continuous i b;exact E.continuous i b
  injective := by rintro (i|i) b;exact D.injective i b;exact E.injective i b
  lands := by rintro (i|i) b t;exact .inl (D.lands ..);exact .inr (E.lands ..)
  hits := by
    rintro (i|i) b t (j|j) c h
    · obtain ⟨rfl,rfl,rfl⟩ := D.hits i b t j c h
      exact ⟨rfl,rfl,rfl⟩
    · have h : D.run i b t = E.run j c half := h
      exact (E.off j c (m ⟨h ▸ D.lands i b t,E.lands ..⟩).2).elim
    · have h : E.run i b t = D.run j c half := h
      exact (D.off j c (m ⟨D.lands ..,h ▸ E.lands i b t⟩).1).elim
    obtain ⟨rfl,rfl,rfl⟩ := E.hits i b t j c h
    exact ⟨rfl,rfl,rfl⟩

theorem cut_join (m : A ∩ B ⊆ D.cut ∩ E.cut) :
    (D.join E m).cut = D.cut ∪ E.cut := by
  ext x
  constructor
  · rintro ⟨a|a,h⟩
    · exact .inl ⟨a,fun i => h (.inl i)⟩
    exact .inr ⟨a,fun i => h (.inr i)⟩
  rintro (a|a)
  · refine ⟨.inl a.1,?_⟩
    rintro (i|i) b e
    · exact a.2 i b e
    exact (m ⟨a.1,e.symm ▸ E.lands i b half⟩).2.2 i b e
  refine ⟨.inr a.1,?_⟩
  rintro (i|i) b e
  · exact (m ⟨e.symm ▸ D.lands i b half,a.1⟩).1.2 i b e
  exact a.2 i b e

theorem within (a : IsClosed A) (h : ContinuousOn f D.cut)
    {x} (u : x ∈ A → x ∈ D.cut) : ContinuousWithinAt f D.cut x := by
  by_cases k : x ∈ A
  · exact h _ (u k)
  exact continuousWithinAt_of_notMem_closure fun w => k (a.closure_subset (closure_mono D.sub w))

theorem rule_join (m : A ∩ B ⊆ D.cut ∩ E.cut)
    (a : IsClosed A) (b : IsClosed B) (s : α → Bool) (t : β → Bool) :
    (D.join E m).rule (Sum.elim s t) = (D.rule s).joint (E.rule t) := by
  apply Rule.ext (D.cut_join E m)
  intro f
  change ContinuousOn f (D.join E m).cut ∧ _ ↔ _
  rw [cut_join]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨⟨p.mono subset_union_left,fun i => q (.inl i)⟩,
      p.mono subset_union_right,fun i => q (.inr i)⟩
  rintro ⟨⟨p,q⟩,r,l⟩
  constructor
  · rintro x (h|h)
    · exact (p x h).union (E.within b r (fun j => (m ⟨h.1,j⟩).2))
    exact (D.within a p (fun j => (m ⟨j,h.1⟩).1)).union (r _ h)
  rintro (i|i)
  · exact q i
  exact l i

end Strands

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
