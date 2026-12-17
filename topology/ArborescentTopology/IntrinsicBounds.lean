import ArborescentTopology.IntrinsicJones

/-!
# Finiteness and stability without a preferred presentation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Diagram Raw Raw.Laurent
open scoped Classical

variable {K L : Set RoundThree} {n m : ℕ} {f g : ℤ → ℤ}

open Direct Listing

variable {J : Poly}

theorem finite_curvature (k : ℤ) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K J}, ArborescentKnot K → HasJones K (coeff J) →
        V.UnitVal (value J) → curvature J ≤ k → ∃ L ∈ S, Ambient K L := by
  obtain ⟨S,h,g⟩ := Listing.finite_curvature k
  refine ⟨S,h,?_⟩
  rintro K J ⟨a,⟨P⟩⟩ j u t
  obtain ⟨b,c⟩ := j.data P a.connected
  exact g P a.connected (by rwa [b]) (by rwa [c])

theorem finite_jets (a b c : ℤ) (u : V.UnitVal a) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K J}, ArborescentKnot K → HasJones K (coeff J) →
        value J = a → linearTerm J = b → quadraticTerm J = c → ∃ L ∈ S, Ambient K L := by
  obtain ⟨S,h,g⟩ := Listing.finite_jets a b c u
  refine ⟨S,h,?_⟩
  rintro K J ⟨v,⟨P⟩⟩ j k l t
  have q := j.agree P v.connected
  exact g P v.connected ((q _).trans k) ((q _).trans l) ((q _).trans t)

theorem ArborescentKnot.stable (h : ArborescentKnot K) (j : HasJones K (coeff J))
    (u : V.UnitVal (value J)) :
    ∃ L, ArborescentKnot L ∧ ¬ Contains235 L ∧
      (∃ n, Trimming.Trim K L n) ∧ 4*(crossings L:ℤ) ≤ 5*curvature J - 24*(crossings K:ℤ) ∧
      ∀ J', HasJones L (coeff J') → V.UnitVal (value J') ∧
        28*(crossings L:ℤ) ≤ 5*curvature J' := by
  obtain ⟨P⟩ := h.2
  obtain ⟨a,b⟩ := j.data P h.1.connected
  obtain ⟨s,_,_,_,_,L,t⟩ := complete_stability P h.1.connected (by rwa [a]) (fun _ => ⟨0,0⟩)
  obtain ⟨Q,_⟩ := t.drawing
  refine ⟨L,⟨t.circle,⟨Q⟩⟩,t.exhausted,⟨_,t.cuts⟩,by rw [← b];exact t.crossing,?_⟩
  intro J' j'
  obtain ⟨d,e⟩ := j'.data Q t.circle.connected
  rw [← d,← e]
  exact t.improved Q

end Jones.Arborescent.Pillow.Geometry.Screen
