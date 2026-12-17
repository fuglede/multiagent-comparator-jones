import ArborescentTopology.CableEndpoints

/-!
# From individual drawings of cables to ambient invariance and crossing bounds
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

variable {A B : Network} {C D : OpenBand} {U V : PairData} {s t : Bool}

open Cabling

variable {R T : Frame} {i j : ℤ}

open Diagram Raw.Laurent
variable {n m : ℕ} {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}

/-- A condition on a single projection. There is no comparison with
any other drawing and no requirement to identify the zero framing. -/
def HasBands (P : Projection K n) (a : IsCircle K) :=
  ∃ R : Frame, Ambient K (range R.knot) ∧ ∀ i, AdjacentAt R i (P.diagram a)

theorem HasBands.compare (p : HasBands P a) (q : Ambient L (range T.knot))
    (d : AdjacentAt T i (Q.diagram b)) (h : Ambient K L) :
    P.polynomial a = Q.polynomial b := by
  obtain ⟨R,k,l⟩ := p
  obtain ⟨j,t⟩ := Frame.adjacent (q.symm.trans (h.symm.trans k)) i
  obtain ⟨_,_,u⟩ := d.tracks (l j) t
  exact u.polynomial.symm

theorem HasBands.polynomial (p : HasBands P a) (q : HasBands Q b) (h : Ambient K L) :
    P.polynomial a = Q.polynomial b := by
  obtain ⟨_,k,l⟩ := q
  exact p.compare k (l 0) h

def BandProperty : Prop :=
  ∀ {K : Set RoundThree} {n : ℕ} (P : Projection K n) (a : IsCircle K), HasBands P a

theorem BandProperty.read (r : BandProperty) (E : Presentation K) (c : IsConnected K)
    (Q : Projection L m) (t : Ambient K L) :
    ∃ b : IsCircle L, Q.polynomial b = coeff E.coefficients := by
  obtain ⟨M,j,a,P,e⟩ := Projection.conway E c
  have u := j.symm.trans t
  have b : IsCircle L := by
    obtain ⟨H,_,l⟩ := u
    rw [← l]
    exact a.image _
  exact ⟨b,((r P a).polynomial (r Q b) u).symm.trans e⟩

theorem BandProperty.lower (r : BandProperty) (E : Presentation K) (c : IsConnected K)
    {w : ℤ} (k : Raw.FamilyPoly.Span E.coefficients w) : w ≤ (crossings K:ℤ) := by
  obtain ⟨L,j,Q⟩ := (minimum E).1
  obtain ⟨a,e⟩ := r.read E c Q j
  obtain ⟨l,t,rfl,_,_,_⟩ := k
  exact Q.span a (l := l) (r := t) (by rwa [e]) (by rwa [e])

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
