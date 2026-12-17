import ArborescentTopology.RibbonRecover

/-!
# Extracting the band networks from any spherical knot projection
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

open Diagram

variable {n m : ℕ} {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}

def ofCircuit {π : Equiv.Perm (Visit n)} (h : Cyclic π) (s : Fin n → Bool) : OpenBand :=
  if t : 0 < n then (cut_spine π (⟨0,t⟩,false) h).band s else emptyBand

def FromProjection (P : Projection K n) (a : IsCircle K) (C : OpenBand) :=
  ∃ (π : Equiv.Perm (Visit n)) (h : Cyclic π) (s : Fin n → Bool)
    (l : List (Bool × Bool)), Move (P.diagram a) (ofVisits π s) ∧ C = (ofCircuit h s).twist l

theorem projection_band (P : Projection K n) (a : IsCircle K) :
    ∃ (π : Equiv.Perm (Visit n)) (h : Cyclic π) (s : Fin n → Bool),
      ∀ l, FromProjection P a ((ofCircuit h s).twist l) := by
  obtain ⟨D⟩ := P.list
  obtain ⟨u⟩ := a
  obtain ⟨π,p⟩ := Bracket.ordered D u
  have t : Cyclic π := fun _ => p.all (D.index_injective u)
  exact ⟨π,t,Sense.signAt u D,fun l => ⟨π,t,_,l,P.read ⟨u⟩ p,rfl⟩⟩

def Drawings (A B : Network) (C D : OpenBand) :=
  ∀ s, ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (R : Sampling.Plan U) (T : Sampling.Plan V) (G H : Source → Space)
    (π : Equiv.Perm Bool) (v : Bool → Bool), Drawn G R ∧ Drawn H T ∧
    Represents A C s R.pair ∧ Represents B D s T.pair ∧
    Deforms G (H ∘ relabel π v) ∧ v false = v true

theorem Drawings.tracks {A B C D} (h : Drawings A B C D) : Tracks A B C D := by
  intro s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,u,v,e,t⟩ := h s
  exact ⟨_,_,u,v,p.oriented q e t⟩

theorem Drawings.polynomial {C D} (h : Drawings (P.diagram a) (Q.diagram b) C D) :
    P.polynomial a = Q.polynomial b :=
  h.tracks.polynomial

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
