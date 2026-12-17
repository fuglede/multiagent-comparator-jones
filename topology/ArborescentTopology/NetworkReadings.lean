import ArborescentTopology.NetworkMoves

/-!
# All readings of a single projected knot give equivalent networks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

open Sense

theorem Move.relabel {τ : Equiv.Perm (Visit n)} {d : Fin n → Bool} {e : Equiv.Perm (Fin n)}
    (p : ∀ i, visits e (π i) = τ (visits e i)) (q : ∀ i, c i = d (e i)) :
    Move (ofVisits π c) (ofVisits τ d) := by
  rw [ofVisits,ofVisits]
  split
  · exact .refl _
  refine .rename (visits e) ?_
  rw [List.map_ofFn]
  refine List.Perm.trans ?_ (e.ofFn_comp_perm _)
  apply List.Perm.of_eq
  congr 1
  funext i
  simp only [Function.comp_apply,Gate.map,commute_inverse p,q]
  rfl

theorem Move.reorient (π : Equiv.Perm (Visit n)) (c) :
    Move (ofVisits π c) (ofVisits π.symm c) := by
  rw [ofVisits,ofVisits]
  split
  · exact .refl _
  refine Move.trans (.rename π ?_) (.reverse _)
  rw [List.map_ofFn,List.map_ofFn]
  apply List.Perm.of_eq
  congr 1
  funext i
  simp only [Function.comp_apply,Gate.map,Gate.reverse,Equiv.apply_symm_apply,Equiv.symm_symm]

variable {K : Set RoundThree} {D E : Crossings K n} {u v : Angle ≃ₜ K}

theorem Move.same_projection {τ : Equiv.Perm (Visit n)} (P : Projection K n)
    (p : Next (D.index u) π) (q : Next (E.index v) τ) :
    Move (ofVisits π (signAt u D)) (ofVisits τ (signAt v E)) := by
  obtain ⟨e,h⟩ := names D E
  rcases h.order p q with l|l
  · exact .relabel l (h.sign P u v)
  exact Move.trans (.relabel l (h.sign P u v)) (.symm (.reorient τ _))

theorem Move.width (p : Move (ofVisits π c) (ofVisits τ d)) (k : Cyclic τ)
    {r l} (t : polynomial π c r ≠ 0) (v : polynomial π c l ≠ 0) : r - l ≤ (m:ℤ) := by
  rw [p.equal.polynomial] at t v
  exact Bracket.span k t v

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
