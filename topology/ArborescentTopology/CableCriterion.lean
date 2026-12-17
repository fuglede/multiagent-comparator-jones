import ArborescentTopology.CableRestrict

/-!
# A purely geometric criterion for single-projection cable readings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

variable {R : Route n} {D : Sampling.Plan (Event n m)}
    {g : Event n m × Bool → Source} {k : Event n m → Bool}

open Cabling

variable {T : Frame} {s : Fin n → Bool} {i : ℤ}

def WithClasp (R : Route n) (s : Fin n → Bool) (t : Fin m → Bool) (b : Bool)
    (T : Frame) (i : ℤ) :=
  ∃ (D : Sampling.Plan (Event n m)) (g : Event n m × Bool → Source) (k : Event n m → Bool)
    (G : Source → Space) (r : ℝ), Places D g k ∧ InOrder R g ∧
    D.signAt = twistSigns s (Fin.snoc t b) ∧ Drawn G D ∧ 0 < r ∧ Deforms G ((T.twist i).twin r)

theorem WithClasp.reads {t : Fin m → Bool} {b : Bool} (h : WithClasp R s t b T i)
    {A : Network} (p : Move A (core R.cycle s)) :
    ReadsAt T i A (OpenBand.row m (R.band s) t) b := by
  obtain ⟨D,g,k,G,r,y,z,u,d,l,e⟩ := h
  refine ⟨Event n m,inferInstance,D,G,d,?_,e.trans ((T.twist i).resize l one_pos)⟩
  have v := z.evaluates y u (z.runs y) p
  simpa only [Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last] using v

def TubeDrawings (R : Route n) (s : Fin n → Bool) (T : Frame) :=
  ∀ i : ℤ, ∃ (m : ℕ) (t : Fin m → Bool) (b : Bool),
    WithClasp R s t b T i ∧ WithClasp R s t (!b) T (i+1)

theorem TubeDrawings.at (h : TubeDrawings R s T) {A : Network}
    (p : Move A (core R.cycle s)) (i : ℤ) : AdjacentAt T i A := by
  obtain ⟨m,t,b,q,r⟩ := h i
  refine ⟨OpenBand.row m (R.band s) t,?_⟩
  cases b
  · exact .inl ⟨q.reads p,r.reads p⟩
  exact .inr ⟨q.reads p,r.reads p⟩

theorem TubeDrawings.bands {K : Set RoundThree} {P : Projection K n} {a : Diagram.IsCircle K}
    (h : TubeDrawings R s T) (p : Move (P.diagram a) (core R.cycle s))
    (l : Ambient K (range T.knot)) : HasBands P a :=
  ⟨T,l,h.at p⟩

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
