import ArborescentTopology.DirectedEnds

/-!
# Matching the two regions at opposite ends of each edge
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

variable {D : Crossings K n} {P : Projection K n} {e : Angle ≃ₜ K}
variable {v w : Visit n} {a b : ℝ} {π : Equiv.Perm (Visit n)}

def incident {R : Type} (z : Fin n → Bool → Bool → R) (v : Visit n) (d : Bool) : Set R :=
  if v.2 then {z v.1 false d,z v.1 true d} else {z v.1 d false,z v.1 d true}

/-- A simultaneous choice of charts compatible with the orientation of the source. -/
structure Atlas (P : Projection K n) (D : Crossings K n) (e : Angle ≃ₜ K) where
  frame : ∀ i, Frame P (D.hi i) (D.lo i)
  order : ∀ i t, Ordered e ((frame i).f t)
  radius : Fin n → ℝ
  square : ∀ i, Sectors (frame i) (radius i)

theorem atlas (P : Projection K n) (D : Crossings K n) (e : Angle ≃ₜ K) :
    Nonempty (Atlas P D e) := by
  choose F o using ordered_frame e P D
  choose r u using fun i => (F i).sectors e (D.disjoint i i)
  exact ⟨F,o,r,fun i => (u i).some⟩

namespace Atlas

variable (A : Atlas P D e)

def region (i : Fin n) := (A.square i).zone

theorem middle (v : Visit n) : (A.frame v.1).f v.2 half = D.atVisit v := by
  rcases v with ⟨i,_|_⟩
  · exact (A.frame i).first
  exact (A.frame i).second

theorem edge {t : I} {d : Bool} (k : LocalCrossing.coord t ∈ sector (A.radius v.1) d) :
    P.touching ((A.frame v.1).f v.2 t) = incident A.region v d := by
  rcases v with ⟨i,_|_⟩
  · exact ((A.square i).row_eq e k).1
  exact ((A.square i).col_eq e k).1

theorem both (h : Arc (D.index e) v w a b) {t : ℝ} (k : t ∈ Set.Ioo a b) :
    P.touching (e (phase t)) = incident A.region v true ∧
    P.touching (e (phase t)) = incident A.region w false := by
  have p : phase a = e.symm ((A.frame v.1).f v.2 half) := by rw [A.middle];exact h.1
  have q : phase b = e.symm ((A.frame w.1).f w.2 half) := by rw [A.middle];exact h.2.1
  obtain ⟨u,i,s,m,j⟩ := (A.order _ _).after p h.2.2.1 (A.square _).pos
  obtain ⟨l,d,y,f,g⟩ := (A.order _ _).before q h.2.2.1 (A.square _).pos
  constructor
  · rw [h.constant P k m,j]
    exact A.edge i
  rw [h.constant P k f,g]
  exact A.edge d

theorem match_edge (h : Arc (D.index e) v w a b) :
    incident A.region v true = incident A.region w false := by
  obtain ⟨_,k⟩ := Set.nonempty_Ioo.mpr h.2.2.1
  obtain ⟨p,q⟩ := A.both h k
  exact p.symm.trans q

end Atlas

end Jones.Arborescent.Pillow.Geometry.Screen
