import ArborescentTopology.ExtendSides

/-!
# Local extensions across the seams in a branched double cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
variable {P : Ports Z X Y}

theorem extend_sewn (l : LocalExtension X) (r : LocalExtension Y) (s : LocalExtension Z)
    {d : P.Space → ℝ} (t : Continuous d)
    (a : ∀ x, d x ≤ 0 → x ∈ Set.range P.left) (b : ∀ x, 0 ≤ d x → x ∈ Set.range P.right) :
    LocalExtension P.Space := by
  intro x V v
  rcases lt_trichotomy (d x) 0 with j|j|j
  · obtain ⟨U,u,p⟩ := l.embedded P.left_embedding (a x j.le) v
    refine ⟨U ∩ d ⁻¹' Set.Iio 0,inter_mem u (t.continuousAt (gt_mem_nhds j)),?_⟩
    exact Extends.mono (A := U ∩ d ⁻¹' Set.Iio 0) (p.enlarge Set.inter_subset_left) (fun z k => ⟨k.1,a _ (le_of_lt k.2)⟩)
  · let i := P.left ∘ P.l
    have m (z) (e : d z = 0) : z ∈ Set.range i := by
      obtain ⟨u,h⟩ := a _ e.le
      obtain ⟨w,k⟩ := b _ e.ge
      obtain ⟨y,rfl,_⟩ := P.meet.mp (h.trans k.symm)
      exact ⟨y,h⟩
    obtain ⟨U,u,p⟩ := l.embedded P.left_embedding (a x j.le) v
    obtain ⟨W,w,q⟩ := r.embedded P.right_embedding (b x j.ge) v
    obtain ⟨N,n,o⟩ := s.embedded (P.left_embedding.comp P.a) (m x j) (inter_mem u w)
    have g : (U ∩ W) ∩ Set.range i ⊆
        (U ∩ Set.range P.left) ∩ (W ∩ Set.range P.right) := by
      rintro _ ⟨⟨j,k⟩,z,rfl⟩
      exact ⟨⟨j,_,rfl⟩,⟨k,_,(P.seam z).symm⟩⟩
    refine ⟨(U ∩ W) ∩ N,inter_mem (inter_mem u w) n,
      extend_union (p.enlarge Set.inter_subset_left) (q.enlarge Set.inter_subset_left)
        (Extends.mono (A := ((U ∩ W) ∩ N) ∩ Set.range i) (o.enlarge g) (fun z k => ⟨k.1.2,k.2⟩)) d t ?_ ?_ m⟩
    · exact fun z k e => ⟨k.1.1,a z e⟩
    exact fun z k e => ⟨k.1.2,b z e⟩
  obtain ⟨U,u,p⟩ := r.embedded P.right_embedding (b x j.le) v
  refine ⟨U ∩ d ⁻¹' Set.Ioi 0,inter_mem u (t.continuousAt (lt_mem_nhds j)),?_⟩
  exact Extends.mono (A := U ∩ d ⁻¹' Set.Ioi 0) (p.enlarge Set.inter_subset_left) (fun z k => ⟨k.1,b _ (le_of_lt k.2)⟩)

open Metric

theorem cover_extension {W : Type} [MetricSpace W] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B} {f g : Ball → W}
    (m : Match P C D f g) (l : LocalExtension X) (r : LocalExtension Y) (s : LocalExtension Z) :
    LocalExtension P.Space := by
  have := ball_connected
  let L := Set.range f
  let R := Set.range g
  have w : IsClosed L := (isCompact_range m.left.continuous).isClosed
  have z : IsClosed R := (isCompact_range m.right.continuous).isClosed
  let d (u : P.Space) := infDist (m.map u) L - infDist (m.map u) R
  have t : Continuous d :=
    ((continuous_infDist_pt L).comp m.continuous).sub ((continuous_infDist_pt R).comp m.continuous)
  apply extend_sewn l r s t
  · intro u e
    rcases P.sides u with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,rfl⟩
    rw [show d (P.right y) = infDist (m.map (P.right y)) L from
      sub_eq_self.mpr (infDist_zero_of_mem (show m.map (P.right y) ∈ R from ⟨_,rfl⟩))] at e
    obtain ⟨b,h⟩ := (w.mem_iff_infDist_zero (Set.range_nonempty f)).mpr
      (le_antisymm e infDist_nonneg)
    obtain ⟨x,rfl⟩ := C.branch.quotient.surjective b
    rcases (m.orbit (P.right y) (P.left x)).mp h.symm with j|j
    · exact ⟨_,j.symm⟩
    exact ⟨C.deck x,j.symm⟩
  intro u e
  rcases P.sides u with ⟨x,rfl⟩|⟨y,rfl⟩
  · have a := sub_nonneg.mp e
    rw [infDist_zero_of_mem (show m.map (P.left x) ∈ L from ⟨_,rfl⟩)] at a
    obtain ⟨b,h⟩ := (z.mem_iff_infDist_zero (Set.range_nonempty g)).mpr
      (le_antisymm a infDist_nonneg)
    obtain ⟨y,rfl⟩ := D.branch.quotient.surjective b
    rcases (m.orbit (P.left x) (P.right y)).mp h.symm with j|j
    · exact ⟨_,j.symm⟩
    exact ⟨D.deck y,j.symm⟩
  exact ⟨_,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Periods
