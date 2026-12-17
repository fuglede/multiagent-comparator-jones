import ArborescentTopology.AxisSwap

/-!
# Directed charts and the crossing sign of a spherical projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

open LocalCrossing

variable {K : Set RoundThree} {k : ℕ} {u : Angle ≃ₜ K} {D : Crossings K k} {i : Fin k}

theorem chart_exists (P : Projection K k) (u : Angle ≃ₜ K) (D : Crossings K k) (i : Fin k) :
    ∃ F, Chart u D i F := by
  obtain ⟨m,H,a,o,neq,c,l⟩ := P.transverse _ (show view (D.hi i).val ∈ doubles view K from
    ⟨_,(D.hi i).prop,_,(D.lo i).prop,mt Subtype.ext (D.disjoint i i),rfl,(D.same i).symm⟩)
  let f (b t) : K := ⟨a b t,(l b t).1.1⟩
  have v (b t) : (view (f b t).val).1 = H (diagonal b t) := (l b t).2
  have j (b) : Function.Injective (f b) := by
    intro t s h
    apply LocalCrossing.axis_inj b
    apply slant.injective
    apply H.injective
    rw [slant_axis,slant_axis,← v,← v,h]
  have z (b) : view (f b Patch.half).val = view (D.hi i).val := by
    apply P.project_eq.mp
    apply side_inj m
    · change 0 ≤ (direction (P.project _)).val.2 * _
      rw [P.project_view]
      exact (l _ _).1.2
    · change 0 ≤ (direction (P.project _)).val.2 * _
      rw [P.project_view]
      exact mul_self_nonneg _
    change (direction (P.project _)).val.1 = (direction (P.project _)).val.1
    rw [P.project_view,P.project_view,v,← slant_axis,axis_half]
    simpa [slant] using o
  have pair (b) : f b Patch.half = D.hi i ∨ f b Patch.half = D.lo i := by
    rcases P.binary _ (f b Patch.half).prop _ (D.hi i).prop _ (D.lo i).prop (z b)
        ((z b).trans (D.same i)) with q|q|q
    · exact .inl (Subtype.ext q)
    · exact .inr (Subtype.ext q)
    exact (D.disjoint i i (Subtype.ext q)).elim
  have sw : ∃ s : Bool, ∀ b : Bool, f (b ^^ s) Patch.half = D.atVisit (i,b) := by
    have ns : f false Patch.half ≠ f true Patch.half := fun h => neq (congrArg Subtype.val h)
    rcases pair false with h|h <;> rcases pair true with t|t
    · exact (ns (h.trans t.symm)).elim
    · exact ⟨false,fun b => by cases b;exact h;exact t⟩
    · exact ⟨true,fun b => by cases b;exact t;exact h⟩
    exact (ns (h.trans t.symm)).elim
  obtain ⟨s,w⟩ := sw
  choose d r using fun b : Bool => LocalCrossing.order u
    ((c (b ^^ s)).subtype_mk _) (j (b ^^ s))
  exact ⟨_,make_chart (f := fun b => f (b ^^ s)) (s := s) r w (fun _ _ => v _ _)⟩

def face (D : Crossings K k) (i : Fin k) := decide ((view (D.hi i).val).2 < 0)

/-- True for positive crossings. The rear hemisphere uses the opposite orientation. -/
def signAt (u : Angle ≃ₜ K) (D : Crossings K k) (i : Fin k) :=
  decide (∃ F, Chart u D i F ∧ reverses F = face D i)

theorem Chart.sign (h : Chart u D i F) : signAt u D i = !(reverses F ^^ face D i) := by
  have v : (∃ G, Chart u D i G ∧ reverses G = face D i) ↔ reverses F = face D i :=
    ⟨fun ⟨_,a,b⟩ => (h.unique a).trans b,fun r => ⟨F,h,r⟩⟩
  simp only [signAt,v]
  cases reverses F <;> cases face D i <;> rfl

def normalized (u : Angle ≃ₜ K) (D : Crossings K k) (π : Equiv.Perm (Visit k)) :=
  Bracket.polynomial π (signAt u D)

theorem span {π : Equiv.Perm (Visit k)} (a : CircuitOrder.Next (D.index u) π) {r l}
    (b : normalized u D π r ≠ 0) (c : normalized u D π l ≠ 0) : r - l ≤ (k:ℤ) :=
  Bracket.projected D u a b c

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
