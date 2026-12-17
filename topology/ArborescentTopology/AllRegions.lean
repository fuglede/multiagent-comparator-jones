import ArborescentTopology.EndFaces

/-!
# Every complementary component occurs at some corner
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

variable {D : Crossings K n} {P : Projection K n} {e : Angle ≃ₜ K}
variable {v w : Visit n} {a b : ℝ} {π : Equiv.Perm (Visit n)}

theorem incident_mem {R : Type} {z : Fin n → Bool → Bool → R} {d : Bool} {U}
    (h : U ∈ incident z v d) : ∃ i a b, U = z i a b := by
  refine ⟨v.1,?_⟩
  unfold incident at h
  split at h
  · rcases h with p|p
    · exact ⟨false,d,p⟩
    exact ⟨true,d,p⟩
  rcases h with p|p
  · exact ⟨d,false,p⟩
  exact ⟨d,true,p⟩

theorem Projection.touches (e : Angle ≃ₜ K) {U} (m : U ∈ rooms P.shadow) :
    ∃ x, U ∈ P.touching x := by
  have := boundary_simple
  have v : (frontier U).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun w => ?_
    have h := (isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr w)).resolve_left
      m.2.1.nonempty.ne_empty
    exact Set.disjoint_left.mp m.2.2.1
      (h.symm ▸ Set.mem_univ (P.project (e 0))) (Set.mem_range_self _)
  obtain ⟨y,k⟩ := v
  obtain ⟨x,rfl⟩ := m.2.2.2 k
  exact ⟨x,m,k⟩

namespace Atlas

variable (A : Atlas P D e)

theorem at_mark {U} (m : U ∈ P.touching (D.atVisit v)) :
    ∃ i a b, U = A.region i a b := by
  have j : (A.frame v.1).put 0 ∈ frontier U := by
    rw [Frame.center,show P.project (D.hi v.1) = P.project (D.atVisit v) from by
      unfold Crossings.atVisit
      split
      · exact P.project_eq.mpr (D.same v.1)
      rfl]
    exact m.2
  have d : |(0:ℝ)| < A.radius v.1 := by rw [abs_zero];exact (A.square _).pos
  obtain ⟨a,b,_,l⟩ := (A.square v.1).approach d d m.1 j univ_mem
  exact ⟨_,a,b,l⟩

theorem exhaust (k : 0 < n) (p : Next (D.index e) π) {U} (m : U ∈ rooms P.shadow) :
    ∃ i a b, U = A.region i a b := by
  have := visit_nontrivial k
  obtain ⟨x,h⟩ := Projection.touches e m
  by_cases d : ∃ v, x = D.atVisit v
  · obtain ⟨v,rfl⟩ := d
    exact A.at_mark h
  obtain ⟨v,l⟩ := inside π (x := e.symm x) (g := D.index e)
    (fun i s => d ⟨i,e.symm.injective s⟩)
  obtain ⟨a,b,u⟩ := p.arc (D.index_injective e) v
  obtain ⟨t,z,w⟩ := (between u).mpr l
  rw [← e.eq_symm_apply.mp w,(A.both u z).1] at h
  exact incident_mem h

end Atlas

end Jones.Arborescent.Pillow.Geometry.Screen
