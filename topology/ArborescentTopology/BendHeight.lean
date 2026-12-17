import ArborescentTopology.BendRatio

/-!
# Ambient equivalence for any continuous heights with the same marked overpasses
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

theorem descent {X : Type} [TopologicalSpace X] [CompactSpace X]
    {j : X → Plane} {g : X → ℝ} (a : Continuous j) (c : Continuous g)
    (h : ∀ x y, j x = j y → g x = g y) :
    ∃ b : Plane → ℝ, Continuous b ∧ ∀ x, b (j x) = g x := by
  obtain ⟨f,t,e⟩ := Graph.factor
    (IsQuotientMap.of_surjective_continuous rangeFactorization_surjective a.rangeFactorization)
    c (fun x y k => h x y (congrArg Subtype.val k))
  obtain ⟨b,v⟩ := ContinuousMap.exists_restrict_eq (isCompact_range a).isClosed
    (⟨f,t⟩ : C(range j,ℝ))
  exact ⟨b,b.continuous,fun x => (DFunLike.congr_fun v (rangeFactorization j x)).trans (e x)⟩

theorem affine_match (p : Marked F m s) (q : Marked G m s) (e : ∀ z, (F z).1 = (G z).1) :
    ∃ a b, Continuous a ∧ Continuous b ∧ (∀ x, 0 < a x) ∧ vertical a b ∘ F = G := by
  obtain ⟨a,c,v,k⟩ := ratio p q
  let g (z) := (G z).2 - a (F z).1 * (F z).2
  have t : Continuous g := q.cont.snd.sub ((c.comp p.cont.fst).mul p.cont.snd)
  have l (i) : g (m (i,false)) = g (m (i,true)) := by
    have j := k i
    unfold foot jump at j
    unfold g
    rw [← p.crosses i]
    linarith
  have b (x y) (u : (F x).1 = (F y).1) : g x = g y := by
    rcases p.fibers x y u with rfl|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rfl
    · exact l _
    exact (l _).symm
  obtain ⟨f,d,w⟩ := descent p.cont.fst t b
  refine ⟨a,f,c,d,v,funext fun z => Prod.ext (e z) ?_⟩
  change a (F z).1 * (F z).2 + f (F z).1 = (G z).2
  rw [w]
  exact add_sub_cancel _ _

def knot (F : Angle → Space) := range (Brown.embedPt ∘ F)

theorem spatial {F G : Angle → Space} (h : Ambient (range F) (range G)) :
    Ambient (knot F) (knot G) := by
  rw [knot,knot,range_comp,range_comp]
  exact compactify h

theorem height (p : Marked F m s) (q : Marked G m s) (e : ∀ z, (F z).1 = (G z).1) :
    Ambient (knot F) (knot G) := by
  obtain ⟨a,b,c,d,h,v⟩ := affine_match p q e
  apply spatial
  rw [← v,range_comp]
  exact scale_ambient c d h _

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
