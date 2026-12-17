import ArborescentTopology.FlattenCharted

/-!
# The remaining geometric comparison can be made entirely in the plane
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

def Regularization : Prop :=
  ∀ {n : ℕ} {F : Angle → Space} {m : Visit n → Angle} {s : Fin n → Bool},
    Charted F m s → Redraw F m s

theorem Regularization.realizes (r : Regularization) (P : Projection K n)
    (a : IsCircle K) : Realizes P a := by
  obtain ⟨p,h⟩ := pole P a
  obtain ⟨D⟩ := P.list
  obtain ⟨e⟩ := a
  exact h.realizes P D e (r (h.charted P D e))

theorem Regularization.polynomial {k : ℕ} {Q : Projection L k}
    (r : Regularization) (a : IsCircle K) (b : IsCircle L) (t : Ambient K L) :
    P.polynomial a = Q.polynomial b :=
  (r.realizes P a).polynomial (r.realizes Q b) t

theorem Regularization.read (r : Regularization) (E : Presentation K) (c : IsConnected K)
    (Q : Projection L n) (t : Ambient K L) :
    ∃ b : IsCircle L, Q.polynomial b = Raw.Laurent.coeff E.coefficients := by
  obtain ⟨M,j,a,P,e⟩ := Projection.conway E c
  have u := j.symm.trans t
  exact ⟨a.motion u,(r.polynomial (P:=P) (Q:=Q) a (a.motion u) u).symm.trans e⟩

theorem Regularization.lower (r : Regularization) (E : Presentation K) (c : IsConnected K)
    {w : ℤ} (k : Raw.FamilyPoly.Span E.coefficients w) : w ≤ (crossings K:ℤ) := by
  obtain ⟨L,j,Q⟩ := (minimum E).1
  obtain ⟨a,e⟩ := r.read E c Q j
  obtain ⟨l,t,rfl,_,_,_⟩ := k
  exact Q.span a (l := l) (r := t) (by rwa [e]) (by rwa [e])

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
