import ArborescentTopology.FollowEdge

/-!
# A feedback arc set supplies seeds for the double branched cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

variable {D : Crossings K n} {P : Projection K n} {e : Angle ≃ₜ K}
variable {v w : Visit n} {a b : ℝ} {π : Equiv.Perm (Visit n)}

variable {S : Set (Visit n)}

/-- Deleting these directed edges leaves a graph in which every nonempty
induced subgraph has a source. -/
def Feedback (π : Equiv.Perm (Visit n)) (S : Set (Visit n)) : Prop :=
  ∀ M : Set (Fin n), M.Nonempty → ∃ i ∈ M, ∀ b,
    π.symm (i,b) ∈ S ∨ (π.symm (i,b)).1 ∉ M

theorem Feedback.nonempty (f : Feedback π S) (z : 0 < n) : S.Nonempty := by
  obtain ⟨i,_,h⟩ := f Set.univ ⟨⟨0,z⟩,Set.mem_univ _⟩
  exact ⟨_,(h false).resolve_right (fun k => k (Set.mem_univ _))⟩

theorem Feedback.full {G : Set K} (f : Feedback π S)
    (g : D.Follows G) (l : ∀ v, v ∈ S ∨ D.atVisit v ∈ G →
      D.atVisit (π v) ∈ _root_.closure G) : ∀ i, D.hi i ∈ G := by
  let M := { i : Fin n | ¬ ∀ b, D.atVisit (i,b) ∈ G }
  intro i
  by_contra v
  obtain ⟨j,h,k⟩ := f M ⟨i,fun r => v (r false)⟩
  apply h
  apply g.both
  intro b
  let u := π.symm (j,b)
  have w : u ∈ S ∨ D.atVisit u ∈ G := by
    rcases k b with q|q
    · exact .inl q
    exact .inr ((not_not.mp (show ¬ ¬ ∀ t, D.atVisit (u.1,t) ∈ G from q)) u.2)
  have t := l _ w
  rwa [show π u = (j,b) from π.apply_symm_apply _] at t

theorem Feedback.select (f : Feedback π S) (z : 0 < n) (p : Next (D.index e) π)
    {m : ℕ} (a : S ≃ Fin m) :
    ∃ x : Fin m → K, (∀ i j, x i ≠ D.lo j) ∧ D.Determines x := by
  have := visit_nontrivial z
  have := isConnected_iff_connectedSpace.mp (IsCircle.connected (show IsCircle K from ⟨e⟩))
  choose u v h using p.arc (D.index_injective e)
  choose t k using fun i => Set.nonempty_Ioo.mpr (h i).2.2.1
  let x (i : Visit n) := e (phase (t i))
  refine ⟨fun i => x (a.symm i).val,fun _ j => ((h _).regular _ (k _) j).2,?_⟩
  intro G g d
  apply g.total z
  apply f.full g
  intro i l
  apply (h i).to_end g (k i)
  apply l.imp_left
  intro r
  have y : x (a.symm (a ⟨i,r⟩)).val ∈ G := d _
  rwa [a.symm_apply_apply] at y

end Jones.Arborescent.Pillow.Geometry.Screen
