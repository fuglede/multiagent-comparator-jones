import ArborescentTopology.FlattenDecode

/-!
# The same marked double points in the planar picture
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

open Diagram Bracket.Model.Ribbon Sampling Sampling.Cabling Sampling.Cabling.Collar CircuitOrder

variable {F G : Angle → Space} {m : Visit n → Angle} {s : Fin n → Bool}
    {p : Plane} {D : Crossings K n} {e : Angle ≃ₜ K} {P : Projection K n}

structure Marked (F : Angle → Space) (m : Visit n → Angle) (s : Fin n → Bool) : Prop where
  cont : Continuous F
  distinct : Function.Injective m
  fibers : ∀ z z', (F z).1 = (F z').1 → z = z' ∨
    ∃ i, (z = m (i,false) ∧ z' = m (i,true)) ∨ (z = m (i,true) ∧ z' = m (i,false))
  crosses : ∀ i, (F (m (i,false))).1 = (F (m (i,true))).1
  depth : ∀ i, (F (m (i,false))).2 ≠ (F (m (i,true))).2 ∧
    s i = decide ((F (m (i,true))).2 < (F (m (i,false))).2)

def labels (D : Crossings K n) (e : Angle ≃ₜ K) (s : Fin n → Bool) :=
  D.index e ∘ (Sampling.sides s).symm

theorem label_at (D : Crossings K n) (e : Angle ≃ₜ K) (s : Fin n → Bool)
    (i : Fin n) (b : Bool) : e (labels D e s (i,b)) = D.atVisit (i,b ^^ !(s i)) :=
  e.apply_symm_apply _

theorem label_pair (s : Fin n → Bool) (i : Fin n) (z z' : Angle)
    (h : e z = D.hi i ∧ e z' = D.lo i) :
    (z = labels D e s (i,false) ∧ z' = labels D e s (i,true)) ∨
    (z = labels D e s (i,true) ∧ z' = labels D e s (i,false)) := by
  simp only [← e.injective.eq_iff (a:=z),← e.injective.eq_iff (a:=z'),label_at,h.1,h.2]
  cases s i <;> simp [Crossings.atVisit]

theorem Avoids.marked (h : Avoids K p) (P : Projection K n) (D : Crossings K n)
    (e : Angle ≃ₜ K) (s : Fin n → Bool) : Marked (picture p ∘ e) (labels D e s) s := by
  refine ⟨(h.cont P).comp e.continuous,(D.index_injective e).comp (Sampling.sides s).symm.injective,
    fun z z' v => ?_,fun i => ?_,fun i => ?_⟩
  · rcases D.pair _ _ ((h.same P (e z) (e z')).mp v) with l|⟨i,k|k⟩
    · exact Or.inl (e.injective l)
    · exact Or.inr ⟨i,label_pair s i z z' k⟩
    rcases label_pair s i z' z k.symm with ⟨l,m⟩|⟨l,m⟩
    · exact Or.inr ⟨i,.inr ⟨m,l⟩⟩
    exact Or.inr ⟨i,.inl ⟨m,l⟩⟩
  · simp only [Function.comp_apply,label_at,h.same P]
    cases s i <;> simp [Crossings.atVisit,D.same i]
  simp only [Function.comp_apply,label_at]
  have v := h.above P D i
  cases s i <;> simp [Crossings.atVisit,v,v.ne,v.ne',v.not_gt]

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
