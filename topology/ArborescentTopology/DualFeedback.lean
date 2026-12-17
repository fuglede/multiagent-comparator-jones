import ArborescentTopology.DirectedCycle

/-!
# Dijoins in the dual meet every directed cycle in the projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

namespace PlanarData

variable {B : PlanarData π R} {c : Fin n → Bool}

theorem Coherent.shore (h : B.Coherent c) (z : 0 < n) {x : Visit n → ℚ}
    (a : Balanced π x) (t : ∀ v, 0 ≤ x v) (q : ∃ v, 0 < x v) :
    ∃ U, (B.graph c).Shore U ∧ ∀ v, (B.graph c).Hit U v → 0 < x v := by
  obtain ⟨f,w⟩ := h.potential z a
  obtain ⟨v,u⟩ := q
  let D := B.graph c
  let U := {r | f r ≤ f (D.tail v)}
  have y (i) : f (D.head i) - f (D.tail i) = x i := w i
  refine ⟨U,⟨?_,⟨D.tail v,le_refl (f (D.tail v))⟩,?_⟩,?_⟩
  · intro i l
    exact (sub_nonneg.mp ((y i).symm ▸ t i : 0 ≤ f (D.head i) - f (D.tail i))).trans l
  · intro d
    have m : f (D.head v) ≤ f (D.tail v) :=
      show D.head v ∈ U by rw [d];trivial
    linarith [y v]
  intro i r
  have j : f (D.tail i) ≤ f (D.tail v) := r.1
  have b : ¬ f (D.head i) ≤ f (D.tail v) := r.2
  linarith [y i]

theorem Coherent.feedback (h : B.Coherent c) (z : 0 < n) {S : Set (Visit n)}
    (p : (B.graph c).Meets ∅ S) : Feedback π S := by
  by_contra v
  obtain ⟨x,l,t,q,f⟩ := circulation v
  obtain ⟨U,a,b⟩ := h.shore z l t q
  obtain ⟨u,i,j⟩ := p U ⟨a,fun _ e => e.elim⟩
  exact (b _ j).ne' (f _ i)

theorem Coherent.rank (h : B.Coherent c) (z : 0 < n)
    {K : Set RoundThree} {D : Crossings K n} {e : Patch.Angle ≃ₜ K}
    (p : CircuitOrder.Next (D.index e) π) (t : Projection K n)
    {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W} (a : BranchMap r τ K) (j : Standard τ)
    (w : W) [Group.FG (FundamentalGroup W w)] :
    ∃ (m : ℕ) (C : Fin m → Set R), Group.rank (FundamentalGroup W w) + 1 ≤ m ∧
      (B.graph c).Packing ∅ C ∧ Digraph.Nested C := by
  have := B.regions.2
  obtain ⟨m,S,C,q,f,u,l⟩ := (B.graph c).lucchesi_younger ∅
  exact ⟨m,C,q ▸ (h.feedback z f).rank z p t a j w,u,l⟩

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
