import ArborescentTopology.FreeCircle

/-!
# The Euler count of complementary regions for arbitrary spherical projections
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Winding

variable {K : Set RoundThree} {n : ℕ}

namespace Projection

variable (P : Projection K n)

theorem low_injective (D : Crossings K n) : Function.Injective D.lo := by
  intro i j m
  have v : view (D.hi i).val = view (D.hi j).val := by rw [D.same,D.same,m]
  rcases D.pair _ _ v with e|⟨k,⟨_,e⟩|⟨e,_⟩⟩
  · exact D.distinct e
  · exact (D.disjoint j k e).elim
  exact (D.disjoint i k e).elim

theorem free (k : IsCircle K) : ∃ T : Ties P.shadow (Option (Fin n)), T.Free := by
  obtain ⟨D⟩ := P.list
  obtain ⟨e⟩ := k
  exact free_circle e P.project_cont D.distinct (low_injective D) D.disjoint
    (fun i => P.project_eq.mpr (D.same i)) (fun x y h => D.pair x y (P.project_eq.mp h))

/-- The complement of the projection of an embedded circle has precisely
two more connected regions than double points. -/
theorem euler (k : IsCircle K) :
    Finite (Faces P.shadow) ∧ Nat.card (Faces P.shadow) = n + 2 := by
  obtain ⟨T,h⟩ := P.free k
  exact ⟨T.faces.1,by simpa only [Fintype.card_option,Fintype.card_fin] using T.count (T.full h)⟩

end Projection

end Jones.Arborescent.Pillow.Geometry.Screen
