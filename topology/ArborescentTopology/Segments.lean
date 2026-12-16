import ArborescentTopology.ArrowMaps

/-!
# Joining injective paths at a common endpoint
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Segment (A : Set X) (x y : X) :=
  ∃ p : _root_.Path x y, Function.Injective p ∧ Set.range p = A

/-- Two sets can meet only at a particular point. -/
def MeetOnly (A B : Set X) (x : X) := ∀ z ∈ A, z ∈ B → z = x

namespace Segment

variable {A B : Set X} {x y z : X}

theorem mk {f : I → X} (c : Continuous f) (j : Function.Injective f)
    (a : f 0 = x) (b : f 1 = y) : Segment (Set.range f) x y :=
  ⟨⟨⟨f, c⟩, a, b⟩, j, rfl⟩

theorem endpoints (p : Segment A x y) : x ∈ A ∧ y ∈ A := by
  obtain ⟨f, _, rfl⟩ := p
  exact ⟨⟨0, f.source⟩, ⟨1, f.target⟩⟩

theorem reverse (h : Segment A x y) : Segment A y x := by
  obtain ⟨p, j, rfl⟩ := h
  refine ⟨p.symm, ?_, p.symm_range⟩
  intro u v e
  have t : σ u = σ v := j e
  simpa only [symm_symm] using congrArg unitInterval.symm t

theorem image (h : Segment A x y) {f : X → Y} (c : Continuous f) (j : Function.Injective f) :
    Segment (f '' A) (f x) (f y) := by
  obtain ⟨p, k, rfl⟩ := h
  refine ⟨p.map c, j.comp k, ?_⟩
  rw [← Set.range_comp]
  rfl

theorem append (a : Segment A x y) (b : Segment B y z) (m : MeetOnly A B y) :
    Segment (A ∪ B) x z := by
  obtain ⟨p, i, rfl⟩ := a
  obtain ⟨q, j, rfl⟩ := b
  refine ⟨p.trans q, ?_, p.trans_range q⟩
  have off (s t : I) (e : p s = q t) : t = 0 := by
    exact j ((m _ ⟨s,e⟩ ⟨t,rfl⟩).trans q.source.symm)
  intro s t e
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at e
  apply Subtype.ext
  split at e <;> split at e
  · have u := congrArg Subtype.val (i e)
    dsimp at u
    linarith
  · have u := congrArg Subtype.val (off _ _ e)
    change 2 * (t : ℝ) - 1 = 0 at u
    linarith
  · have u := congrArg Subtype.val (off _ _ e.symm)
    change 2 * (s : ℝ) - 1 = 0 at u
    linarith
  · have u := congrArg Subtype.val (j e)
    dsimp at u
    linarith

end Segment

end Jones.Arborescent.Pillow.Geometry.Diagram
