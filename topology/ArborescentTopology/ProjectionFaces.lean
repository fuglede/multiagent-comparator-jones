import ArborescentTopology.CircleTies

/-!
# An upper bound on the number of faces of the spherical projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Winding

variable {K : Set RoundThree} {n : ℕ}

namespace Projection

variable (P : Projection K n)

def project (x : K) : Boundary := double_square.choose.symm ⟨view x.val,P.unit _ x.prop⟩

theorem project_cont : Continuous P.project :=
  double_square.choose.symm.continuous.comp (P.view_cont.domRestrict.subtype_mk _)

theorem project_view (x) : (direction (P.project x)).val = view x.val :=
  congrArg Subtype.val (double_square.choose.apply_symm_apply _)

theorem project_eq {x y : K} : P.project x = P.project y ↔ view x.val = view y.val :=
  ⟨fun h => by rw [← P.project_view x,h,P.project_view],
    fun h => congrArg double_square.choose.symm (Subtype.ext h)⟩

def shadow := Set.range P.project

theorem shadow_closed (k : IsCircle K) : IsClosed P.shadow := by
  obtain ⟨e⟩ := k
  have := e.compactSpace
  exact (isCompact_range P.project_cont).isClosed

theorem ties (k : IsCircle K) : Nonempty (Ties P.shadow (Option (Fin n))) := by
  obtain ⟨D⟩ := P.list
  obtain ⟨e⟩ := k
  exact circle_ties e P.project_cont (l := D.hi) (r := D.lo)
    (fun i => P.project_eq.mpr (D.same i)) (fun x y h => D.pair x y (P.project_eq.mp h))

/-- The actual complementary regions are finite, with at most two
more regions than crossings. This uses only binary fibres and no
piecewise linearity of the arcs between crossings. -/
theorem faces (k : IsCircle K) :
    Finite (Faces P.shadow) ∧ Nat.card (Faces P.shadow) ≤ n + 2 := by
  obtain ⟨T⟩ := P.ties k
  simpa only [Fintype.card_option,Fintype.card_fin] using T.faces

end Projection

end Jones.Arborescent.Pillow.Geometry.Screen
