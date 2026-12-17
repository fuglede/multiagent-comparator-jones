import ArborescentTopology.FlattenMarks

/-!
# Reducing ambient comparison to regularizing a marked planar curve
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

def Redraw (F : Angle → Space) (m : Visit n → Angle) (s : Fin n → Bool) :=
  ∃ (c : Angle → Plane) (g : Angle → ℝ) (u : Visit n → ℝ),
    Ambient (range (Brown.embedPt ∘ F)) (range (Brown.embedPt ∘ arc c g)) ∧
    RegularCurve c g u s ∧ Function.Injective u ∧
    ∀ π : Equiv.Perm (Visit n), Next m π → Next (phase ∘ u) π

def Realizes (P : Projection K n) (a : IsCircle K) :=
  ∃ R : Frame, Ambient (mirror '' K) (range R.knot) ∧ ∀ i, AdjacentAt R i (P.diagram a)

theorem Avoids.realizes (h : Avoids K p) (P : Projection K n) (D : Crossings K n)
    (e : Angle ≃ₜ K) (l : Redraw (picture p ∘ e) (labels D e (Sense.signAt e D))
      (Sense.signAt e D)) : Realizes P ⟨e⟩ := by
  obtain ⟨c,g,u,k,f,i,v⟩ := l
  obtain ⟨A,w,a,d,y,t,j⟩ := f.standard
  have b : range (Brown.embedPt ∘ picture p ∘ e) =
      range (Brown.embedPt ∘ (picture p : K → Space)) :=
    e.surjective.range_comp (Brown.embedPt ∘ (picture p : K → Space))
  rw [b] at k
  refine ⟨A,by rw [y]; exact (h.ambient P (isCompact_iff_compactSpace.mpr e.compactSpace)).trans k,?_⟩
  obtain ⟨π,_,z,r⟩ := projection_core P ⟨e⟩ D e
  obtain ⟨R,j',o⟩ := route_for j (t.interval.le.trans t.finish) i (v π z)
  exact (t.tube o).at (by rwa [j'])

theorem Realizes.polynomial {k : ℕ} {Q : Projection L k} {a : IsCircle K} {b : IsCircle L}
    (p : Realizes P a) (q : Realizes Q b) (t : Ambient K L) :
    P.polynomial a = Q.polynomial b := by
  obtain ⟨R,h,r⟩ := p
  obtain ⟨T,k,l⟩ := q
  obtain ⟨j,u⟩ := Frame.adjacent (k.symm.trans ((t.transport mirror).symm.trans h)) 0
  obtain ⟨_,_,v⟩ := (l 0).tracks (r j) u
  exact v.polynomial.symm

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
