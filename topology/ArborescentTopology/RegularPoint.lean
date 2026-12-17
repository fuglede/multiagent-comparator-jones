import ArborescentTopology.FrameNeighborhood

/-!
# Two distinct regions at every singly covered point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Winding Patch

variable {K : Set RoundThree} {n : ℕ}

namespace Projection

variable (P : Projection K n)

variable (D : Crossings K n) (e : Angle ≃ₜ K)

include D e in
theorem regular_point (x : K) (h : ∀ y, P.project y = P.project x → y = x) :
    (P.touching x).ncard = 2 := by
  obtain ⟨t,a⟩ := (e.surjective.comp phase_quotient.surjective) x
  have g : e (phase t) = x := a
  let V := (Set.range D.hi ∪ Set.range D.lo)ᶜ
  have o : IsOpen V := ((Set.finite_range D.hi).union (Set.finite_range D.lo)).isClosed.isOpen_compl
  have k : e (phase t) ∈ V := by
    have d (i) := P.project_eq.mpr (D.same i)
    rw [g]
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact D.disjoint i i (h _ (d i).symm).symm
    exact D.disjoint i i (h _ (d i))
  have j := (e.continuous.comp phase_quotient.continuous).continuousAt (x := t)
  have w : (e ∘ phase) ⁻¹' V ∈ 𝓝 t := j (o.mem_nhds k)
  obtain ⟨l,r,⟨v,u⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem w
    (Ioo_mem_nhds (show t-1/2 < t by linarith) (show t < t+1/2 by linarith)))
  have b : t-1/2 ≤ l := by
    by_contra! p
    have := (s ⟨p,show t-1/2 < r by linarith⟩).2.1
    exact lt_irrefl _ this
  have c : r ≤ t+1/2 := by
    by_contra! p
    have := (s ⟨show l < t+1/2 by linarith,p⟩).2.2
    exact lt_irrefl _ this
  obtain ⟨U,W,d,z⟩ := P.strand D e (v.trans u) (by linarith) (fun y m i =>
    ⟨fun f => (s m).1 (.inl ⟨i,f.symm⟩),fun f => (s m).1 (.inr ⟨i,f.symm⟩)⟩)
  rw [← g,z t ⟨v,u⟩,Set.ncard_pair d]

end Projection

end Jones.Arborescent.Pillow.Geometry.Screen
