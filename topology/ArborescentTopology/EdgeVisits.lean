import ArborescentTopology.CyclicArc

/-!
# Cyclically ordering all overpasses and underpasses
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

abbrev Visit (n : ℕ) := Fin n × Bool

variable (D : Crossings K n) (e : Angle ≃ₜ K)

def Crossings.atVisit (v : Visit n) := if v.2 then D.lo v.1 else D.hi v.1

theorem Crossings.visit_injective : Function.Injective D.atVisit := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
  · exact Prod.ext (D.distinct h) rfl
  · exact (D.disjoint i j h).elim
  · exact (D.disjoint j i h.symm).elim
  exact Prod.ext (Projection.low_injective D h) rfl

def Crossings.index : Visit n → Angle := e.symm ∘ D.atVisit

theorem Crossings.index_injective : Function.Injective (D.index e) :=
  e.symm.injective.comp D.visit_injective

theorem visit_nontrivial (h : 0 < n) : Nontrivial (Visit n) :=
  ⟨⟨(⟨0,h⟩,false),(⟨0,h⟩,true),by simp⟩⟩

theorem Crossings.order (h : 0 < n) : ∃ π : Equiv.Perm (Visit n), Next (D.index e) π := by
  have := visit_nontrivial h
  exact cyclic (D.index_injective e)

variable {D : Crossings K n} {e : Angle ≃ₜ K} {v w : Visit n} {a b : ℝ}

theorem CircuitOrder.Arc.regular (h : Arc (D.index e) v w a b) :
    ∀ t ∈ Set.Ioo a b, ∀ i, e (phase t) ≠ D.hi i ∧ e (phase t) ≠ D.lo i := by
  intro t k i
  have j := h.2.2.2.2 t k
  exact ⟨fun p => j (i,false) (e.eq_symm_apply.mpr p),
    fun p => j (i,true) (e.eq_symm_apply.mpr p)⟩

theorem CircuitOrder.Arc.constant (h : Arc (D.index e) v w a b) (P : Projection K n)
    {s t : ℝ} (l : s ∈ Set.Ioo a b) (u : t ∈ Set.Ioo a b) :
    P.touching (e (phase s)) = P.touching (e (phase t)) := by
  obtain ⟨_,_,_,q⟩ := P.strand D e h.2.2.1 h.2.2.2.1 h.regular
  exact (q _ l).trans (q _ u).symm

end Jones.Arborescent.Pillow.Geometry.Screen
