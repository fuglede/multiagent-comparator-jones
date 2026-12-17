import ArborescentTopology.AllRegions

/-!
# Extracting the finite planar map of a projected knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

variable {D : Crossings K n} {P : Projection K n} {e : Angle ≃ₜ K}
variable {v w : Visit n} {a b : ℝ} {π : Equiv.Perm (Visit n)}

/-- The edges are traversed from visit `v` to visit `π v`. The two entries
at a crossing are the upper and lower visits, in that order. -/
structure PlanarData (π : Equiv.Perm (Visit n)) (R : Type) where
  face : Fin n → Bool → Bool → R
  row : ∀ i a, face i a false ≠ face i a true
  col : ∀ i b, face i false b ≠ face i true b
  matching : ∀ v, incident face v true = incident face (π v) false
  exhaust : ∀ x, ∃ i a b, x = face i a b
  euler : Nat.card R = n + 2
  circuit : ∀ S : Set (Visit n), S.Nonempty → (∀ v ∈ S, π v ∈ S) → S = Set.univ

theorem incident_map {R T : Type} (z : Fin n → Bool → Bool → R) (f : R → T) (v d) :
    f '' incident z v d = incident (fun i a b => f (z i a b)) v d := by
  unfold incident
  split <;> simp

namespace Atlas

variable (A : Atlas P D e)

def face (i : Fin n) (a b : Bool) : rooms P.shadow := ⟨A.region i a b,(A.square i).room a b⟩

theorem planar (k : 0 < n) (p : Next (D.index e) π) :
    ∃ B : PlanarData π (rooms P.shadow), B.face = A.face := by
  have := visit_nontrivial k
  obtain ⟨j,o⟩ := P.euler ⟨e⟩
  refine ⟨⟨A.face,fun i a h => ((A.square i).distinct e a).1 (congrArg Subtype.val h),
    fun i b h => ((A.square i).distinct e b).2 (congrArg Subtype.val h),?_,?_,?_,
    fun _ => p.all (D.index_injective e)⟩,rfl⟩
  · intro v
    obtain ⟨a,b,t⟩ := p.arc (D.index_injective e) v
    apply Set.image_injective.mpr (Subtype.val_injective (p := (· ∈ rooms P.shadow)))
    rw [incident_map,incident_map]
    exact A.match_edge t
  · intro x
    obtain ⟨i,a,b,h⟩ := A.exhaust k p x.prop
    exact ⟨i,a,b,Subtype.ext h⟩
  rw [Nat.card_coe_set_eq,(rooms_count (P.shadow_closed ⟨e⟩)).2,o]

end Atlas

theorem Projection.planar (P : Projection K n) (D : Crossings K n) (e : Angle ≃ₜ K)
    (k : 0 < n) :
    ∃ π : Equiv.Perm (Visit n), Next (D.index e) π ∧ Nonempty (PlanarData π (rooms P.shadow)) := by
  obtain ⟨π,p⟩ := D.order e k
  obtain ⟨A⟩ := atlas P D e
  exact ⟨π,p,(A.planar k p).nonempty⟩

end Jones.Arborescent.Pillow.Geometry.Screen
