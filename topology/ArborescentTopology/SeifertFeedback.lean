import ArborescentTopology.SeifertCycles

/-!
# One feedback edge per oriented smoothing circle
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

theorem Coherent.colors (h : B.Coherent c) {m : ℕ} {C : Fin m → Set R}
    (p : (B.graph c).Packing ∅ C) (q : Digraph.Nested C)
    (u : ∀ v, ∃ i, (B.graph c).Hit (C i) v) :
    m ≤ seifertCount π := by
  choose t a using u
  have b (v) : t v = t (smooth π v) := by
    obtain ⟨⟨i,d⟩,rfl⟩ := π.symm.surjective v
    rw [show smooth π (π.symm (i,d)) = (i,!d) from by simp [smooth]]
    exact (h.turn i d).same p q (a _) (a _)
  choose e l using fun i => (p.1 i).1.hit
  let f (i) := circleOf π (e i)
  have w (i) : t (e i) = i := p.2 _ _ _ (a _) (l _)
  have j : Function.Injective f := by
    intro i k r
    exact (w i).symm.trans ((circle_constant t b r).trans (w k))
  have g := Nat.card_le_card_of_injective f j
  rwa [Nat.card_fin] at g

theorem Coherent.small (h : B.Coherent c) (z : 0 < n) :
    ∃ S, Feedback π S ∧ S.ncard = seifertCount π := by
  have := B.regions.2
  obtain ⟨m,S,C,t,l,p,q⟩ := (B.graph c).lucchesi_younger ∅
  obtain ⟨f,w⟩ := h.potential z (x := fun _ => 1) (fun _ => rfl)
  have v := p.complete l (by rw [Fintype.card_fin];exact t) f w
  have k := h.feedback z l
  exact ⟨S,k,le_antisymm (t.le.trans (h.colors p q v)) k.count⟩

/-- The minimum size of a feedback arc set is precisely the number
of cycles after switching both visits at every crossing. -/
theorem minimum_feedback (B : PlanarData π R) (z : 0 < n) :
    IsLeast {k | ∃ S, Feedback π S ∧ S.ncard = k} (seifertCount π) := by
  obtain ⟨_,h⟩ := B.coherent z
  exact ⟨h.small z,by rintro _ ⟨_,f,rfl⟩;exact f.count⟩

theorem transversal (B : PlanarData π R) (z : 0 < n) :
    ∃ S, Feedback π S ∧ Function.Bijective (fun v : S => circleOf π v.val) := by
  obtain ⟨S,f,l⟩ := (B.minimum_feedback z).1
  let t (v : S) := circleOf π v.val
  let u := Fintype.ofFinite (SeifertCycle π)
  refine ⟨S,f,(Fintype.bijective_iff_surjective_and_card t).mpr ⟨f.surjects,?_⟩⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact l

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
