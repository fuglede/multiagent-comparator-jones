import ArborescentTopology.AssociatedTransport

/-!
# Choosing one point per connected stretch in the upper cap
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

open Holonomy

namespace Layer.Caps

variable {L : Layer K} {C : Caps L} {n : ℕ}

/-- A cover of the branch locus on the upper ball by connected sets.
Overlaps are allowed. -/
structure Upper (C : Caps L) (n : ℕ) where
  part : Fin n → Set Ball
  conn : ∀ i, IsConnected (part i)
  cover : ∀ x, C.cap false x ∈ K ↔ ∃ i, x ∈ part i

variable (U : C.Upper n) (S : C.Sheets r false)

def Upper.sample (i) := (U.conn i).nonempty.choose

theorem Upper.in_part (i) : U.sample i ∈ U.part i := (U.conn i).nonempty.choose_spec

theorem Upper.same {i x} (b : x ∈ U.part i) : S.left x = S.right x :=
  (S.seam _ _).mpr ⟨rfl,(U.cover x).mpr ⟨i,b⟩⟩


/-- Samples of the upper branch locus sufficient to force agreement
of sections of any covering of the double on the full overlap. -/
structure Seeds (C : Caps L) (n : ℕ) where
  sample : Fin n → Ball
  belongs : ∀ i, C.cap false (sample i) ∈ K
  control : ∀ {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
      {r : W → RoundThree} {τ : W → W} (S : C.Sheets r false),
      BranchMap r τ K → ∀ {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E},
      IsCoveringMap p → SectionOn p f (Set.range S.left) → SectionOn p g (Set.range S.right) →
      (∀ i, f (S.left (sample i)) = g (S.right (sample i))) →
      ∀ x, C.cap false x ∈ K → f (S.left x) = g (S.right x)

def Upper.seeds : C.Seeds n where
  sample := U.sample
  belongs i := (U.cover _).mpr ⟨i,U.in_part i⟩
  control := by
    intro W _ _ _ r τ S _ E _ p f g c a b d x h
    obtain ⟨i,q⟩ := (U.cover _).mp h
    have := isConnected_iff_connectedSpace.mp (U.conn i)
    have m : (f ∘ S.left) ∘ (Subtype.val : U.part i → Ball) = (g ∘ S.right) ∘ Subtype.val := by
      apply c.eq_of_comp_eq
        ((a.cont.comp_continuous S.l.continuous (fun x => Set.mem_range_self x)).comp continuous_subtype_val)
        ((b.cont.comp_continuous S.u.continuous (fun x => Set.mem_range_self x)).comp continuous_subtype_val)
        _ ⟨_,U.in_part i⟩ (d i)
      funext y
      exact (a.over _ (Set.mem_range_self _)).trans
        ((U.same S y.prop).trans (b.over _ (Set.mem_range_self _)).symm)
    exact congrFun m ⟨x,q⟩

variable (U : C.Seeds n)

theorem Seeds.point (i) : S.left (U.sample i) = S.right (U.sample i) :=
  (S.seam _ _).mpr ⟨rfl,U.belongs i⟩

variable [CompactSpace W] [T2Space W]

theorem Seeds.combine (h : BranchMap r τ K) (c : IsCoveringMap p)
    (a : SectionOn p f (Set.range S.left)) (b : SectionOn p g (Set.range S.right))
    (d : ∀ i, f (S.left (U.sample i)) = g (S.right (U.sample i))) :
    ∃ k, Continuous k ∧ (∀ x, p (k x) = x) ∧ Set.EqOn k f (Set.range S.left) := by
  have j : Set.EqOn f g (Set.range S.left ∩ Set.range S.right) := by
    rintro _ ⟨⟨x,rfl⟩,y,v⟩
    obtain ⟨rfl,m⟩ := (S.seam _ _).mp v.symm
    exact (U.control S h c a b d _ m).trans (congrArg g v)
  obtain ⟨g',v,l,_⟩ := a.combine b (isCompact_range S.l.continuous).isClosed
    (isCompact_range S.u.continuous).isClosed j
  rw [← S.union] at v
  obtain ⟨k,w,z,e⟩ := C.finish h c v
  exact ⟨k,w,z,fun x u => (e (by rw [S.union];exact .inl u)).trans (l u)⟩

end Layer.Caps

end Jones.Arborescent.Pillow.Geometry.Comparison
