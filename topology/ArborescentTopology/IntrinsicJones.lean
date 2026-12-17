import ArborescentTopology.ConwayJones
import ArborescentTopology.TorusEquality

/-!
# The sharp crossing theorem in terms of the intrinsic polynomial
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Diagram Raw Raw.Laurent
open scoped Classical

variable {K L : Set RoundThree} {n m : ℕ} {f g : ℤ → ℤ}

open Direct Listing

variable {J : Poly}

/-- The Conway class of embedded circles in the round three-sphere. -/
def ArborescentKnot (K : Set RoundThree) :=
  IsCircle K ∧ Nonempty (Presentation K)

theorem ArborescentKnot.jones (h : ArborescentKnot K) : ∃ J, HasJones K (coeff J) := by
  obtain ⟨P⟩ := h.2
  exact ⟨_,conway_jones P h.1.connected⟩

theorem HasJones.agree (j : HasJones K (coeff J)) (P : Presentation K) (h : IsConnected K) :
    ∀ f, Laurent.weight P.coefficients f = Laurent.weight J f :=
  ext_weight (congrFun ((conway_jones P h).unique j))

theorem HasJones.data (j : HasJones K (coeff J)) (P : Presentation K) (h : IsConnected K) :
    value P.coefficients = value J ∧ curvature P.coefficients = curvature J := by
  have k := j.agree P h
  exact ⟨k _,by unfold curvature firstMoment value secondMoment;rw [k,k,k]⟩

theorem ArborescentKnot.sharp (h : ArborescentKnot K) (j : HasJones K (coeff J))
    (u : V.UnitVal (value J)) :
    HasProjection K (crossings K) ∧
    24*(crossings K:ℤ) ≤ 5*curvature J ∧
    (24*(crossings K:ℤ) = 5*curvature J ↔ ∃ n, TorusSums K n) ∧
    (¬Unknotted K → 48 ≤ curvature J) := by
  obtain ⟨P⟩ := h.2
  obtain ⟨a,b⟩ := j.data P h.1.connected
  rw [← b]
  exact torus_sharp P h.1.connected (by rwa [a])

theorem ArborescentKnot.detects (h : ArborescentKnot K) (j : HasJones K f) :
    (∀ n, f n = if n = 0 then 1 else 0) ↔ Unknotted K := by
  obtain ⟨P⟩ := h.2
  rw [j.unique (conway_jones P h.1.connected)]
  exact AtOne.jones_one_iff P

theorem ArborescentKnot.torus (h : ArborescentKnot K) (j : HasJones K (coeff J)) :
    V.UnitVal (value J) ∧ curvature J = 48 ↔ TorusKnot K 3 5 := by
  obtain ⟨P⟩ := h.2
  obtain ⟨a,b⟩ := j.data P h.1.connected
  simpa only [h.1.connected,true_and,a,b] using torus_gap P

end Jones.Arborescent.Pillow.Geometry.Screen
