import ArborescentTopology.FreeSamples

/-!
# Propagating agreement along a directed edge
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

variable {D : Crossings K n} {P : Projection K n} {e : Angle ≃ₜ K}
variable {v w : Visit n} {a b : ℝ} {π : Equiv.Perm (Visit n)}

variable {G : Set K}

namespace CircuitOrder

theorem Arc.propagate (h : Arc (D.index e) v w a b) (g : D.Follows G)
    {t : ℝ} (k : t ∈ Set.Ioo a b) (l : e (phase t) ∈ G) :
    ∀ s ∈ Set.Icc a b, e (phase s) ∈ _root_.closure G := by
  let f := e ∘ phase
  have c := e.continuous.comp phase_quotient.continuous
  have m : Set.Ioo a b ⊆ f ⁻¹' G ∪ f ⁻¹' (_root_.closure G)ᶜ := by
    intro x u
    apply or_iff_not_imp_left.mpr
    intro p q
    obtain ⟨i,r,_⟩ := g.2 _ q p
    exact (h.regular x u i).2 r
  have d : Disjoint (f ⁻¹' G) (f ⁻¹' (_root_.closure G)ᶜ) :=
    Set.disjoint_left.mpr fun _ u z => z (subset_closure u)
  have x := isPreconnected_Ioo.subset_left_of_subset_union (g.1.preimage c)
    (isClosed_closure.isOpen_compl.preimage c) d m ⟨_,k,l⟩
  have j := closure_mono x
  rw [closure_Ioo h.2.2.1.ne] at j
  exact fun _ u => c.closure_preimage_subset G (j u)

theorem Arc.to_end (h : Arc (D.index e) v w a b) (g : D.Follows G)
    {t : ℝ} (k : t ∈ Set.Ioo a b)
    (l : e (phase t) ∈ G ∨ D.atVisit v ∈ G) :
    D.atVisit w ∈ _root_.closure G := by
  have u : ∃ t ∈ Set.Ioo a b, e (phase t) ∈ G := by
    rcases l with m|m
    · exact ⟨t,k,m⟩
    have d : a ∈ _root_.closure (Set.Ioo a b) := by
      rw [closure_Ioo h.2.2.1.ne]
      exact Set.left_mem_Icc.mpr h.2.2.1.le
    have q : e (phase a) ∈ G := by rwa [e.eq_symm_apply.mp h.1]
    obtain ⟨s,r,j⟩ := mem_closure_iff.mp d _ (g.1.preimage
      (e.continuous.comp phase_quotient.continuous)) q
    exact ⟨s,j,r⟩
  obtain ⟨t,j,p⟩ := u
  have r := h.propagate g j p _ (Set.right_mem_Icc.mpr h.2.2.1.le)
  rwa [e.eq_symm_apply.mp h.2.1] at r

end CircuitOrder

theorem Crossings.Follows.both (g : D.Follows G) {i : Fin n}
    (m : ∀ b, D.atVisit (i,b) ∈ _root_.closure G) :
    ∀ b, D.atVisit (i,b) ∈ G := by
  have k : D.hi i ∈ G := by
    by_contra v
    obtain ⟨j,r,_⟩ := g.2 _ (m false) v
    exact D.disjoint i j r
  rintro (_|_)
  · exact k
  by_contra t
  obtain ⟨j,r,u⟩ := g.2 _ (m true) t
  have : i = j := Projection.low_injective D r
  exact u (this ▸ k)

theorem Crossings.Follows.total [ConnectedSpace K] (g : D.Follows G) (z : 0 < n)
    (t : ∀ i, D.hi i ∈ G) : G = Set.univ := by
  have u : IsClosed G := by
    apply closure_subset_iff_isClosed.mp
    intro y h
    by_contra b
    obtain ⟨i,_,e⟩ := g.2 y h b
    exact e (t i)
  exact IsClopen.eq_univ ⟨u,g.1⟩ ⟨_,t ⟨0,z⟩⟩

end Jones.Arborescent.Pillow.Geometry.Screen
