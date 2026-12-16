import ArborescentTopology.Sew

/-!
# The double cover obtained by sewing matching tangle covers
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

variable {Z X Y W : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
variable [TopologicalSpace W] {A B : Set Ball}

/-- Agreement along a seam, including the requirement that the left
port exhaust the entire preimage of the overlap on its side. -/
structure Match (P : Ports Z X Y) (C : TangleCover X A) (D : TangleCover Y B)
    (j k : Ball → W) : Prop where
  left : IsEmbedding j
  right : IsEmbedding k
  onto : ∀ w, (∃ x, j x = w) ∨ ∃ y, k y = w
  glue : ∀ z, j (C.map (P.l z)) = k (D.map (P.r z))
  swap : ∀ z, P.left (C.deck (P.l z)) = P.right (D.deck (P.r z))
  full : ∀ x y, j (C.map x) = k y → ∃ z, P.l z = x

namespace Match

variable {P : Ports Z X Y} {C : TangleCover X A} {D : TangleCover Y B}
variable {j k : Ball → W} (m : Match P C D j k)

def map : P.Space → W := P.combine (f := j ∘ C.map) (g := k ∘ D.map) m.glue

def deck : P.Space → P.Space :=
  P.combine (f := P.left ∘ C.deck) (g := P.right ∘ D.deck) m.swap

theorem map_left (x : X) : m.map (P.left x) = j (C.map x) := rfl
theorem map_right (y : Y) : m.map (P.right y) = k (D.map y) := rfl

theorem deck_left (x : X) : m.deck (P.left x) = P.left (C.deck x) := rfl
theorem deck_right (y : Y) : m.deck (P.right y) = P.right (D.deck y) := rfl

theorem surj : Function.Surjective m.map := by
  intro w
  rcases m.onto w with ⟨x,rfl⟩|⟨y,rfl⟩
  · obtain ⟨a,rfl⟩ := C.branch.quotient.surjective x
    exact ⟨P.left a,rfl⟩
  obtain ⟨b,rfl⟩ := D.branch.quotient.surjective y
  exact ⟨P.right b,rfl⟩

theorem continuous : Continuous m.map :=
  P.continuous_combine _ (m.left.continuous.comp C.branch.quotient.continuous)
    (m.right.continuous.comp D.branch.quotient.continuous)

theorem deck_continuous : Continuous m.deck :=
  P.continuous_combine _ (P.left_continuous.comp C.branch.continuous)
    (P.right_continuous.comp D.branch.continuous)

theorem invol : Function.Involutive m.deck := by
  intro z
  rcases P.sides z with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [m.deck_left,m.deck_left,C.branch.invol x]
  · rw [m.deck_right,m.deck_right,D.branch.invol y]

theorem over (z : P.Space) : m.map (m.deck z) = m.map z := by
  rcases P.sides z with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [m.deck_left,m.map_left,m.map_left,C.branch.over]
  · rw [m.deck_right,m.map_right,m.map_right,D.branch.over]

theorem across (x : X) (y : Y) (e : m.map (P.left x) = m.map (P.right y)) :
    P.left x = P.right y ∨ P.left x = m.deck (P.right y) := by
  obtain ⟨z,rfl⟩ := m.full x (D.map y) e
  rw [m.map_left,m.map_right,m.glue] at e
  rw [P.seam,m.deck_right,P.right_inj.eq_iff,P.right_inj.eq_iff]
  exact (D.branch.orbit _ _).mp (m.right.injective e)

theorem orbit (x y : P.Space) : m.map x = m.map y ↔ x = y ∨ x = m.deck y := by
  refine ⟨fun e => ?_,fun h => h.elim (congrArg m.map) (fun v => (congrArg m.map v).trans (m.over y))⟩
  rcases P.sides x with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases P.sides y with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [m.deck_left,P.left_inj.eq_iff,P.left_inj.eq_iff]
    exact (C.branch.orbit _ _).mp (m.left.injective e)
  · exact m.across u v e
  · rcases m.across v u e.symm with f|f
    · exact .inl f.symm
    · exact .inr ((m.invol _).symm.trans (congrArg m.deck f.symm))
  rw [m.deck_right,P.right_inj.eq_iff,P.right_inj.eq_iff]
  exact (D.branch.orbit _ _).mp (m.right.injective e)

theorem fixed_over {x y : P.Space} (e : m.map x = m.map y) (a : m.deck y = y) :
    m.deck x = x := by
  rw [m.orbit,a,or_self] at e
  rwa [e]

theorem fixed (x : P.Space) : m.map x ∈ j '' A ∪ k '' B ↔ m.deck x = x := by
  constructor
  · rintro (⟨u,h,e⟩|⟨v,h,e⟩)
    · obtain ⟨y,rfl⟩ := C.branch.quotient.surjective u
      apply m.fixed_over (y := P.left y) e.symm
      rw [m.deck_left,(C.branch.fixed y).mp h]
    · obtain ⟨y,rfl⟩ := D.branch.quotient.surjective v
      apply m.fixed_over (y := P.right y) e.symm
      rw [m.deck_right,(D.branch.fixed y).mp h]
  intro f
  rcases P.sides x with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact .inl ⟨_,(C.branch.fixed y).mpr (P.left_inj f),rfl⟩
  · exact .inr ⟨_,(D.branch.fixed y).mpr (P.right_inj f),rfl⟩

theorem branched [CompactSpace X] [CompactSpace Y] [T2Space W] :
    BranchMap m.map m.deck (j '' A ∪ k '' B) :=
  ⟨.of_surjective_continuous m.surj m.continuous,m.deck_continuous,m.invol,m.orbit,m.fixed⟩

end Match

end Jones.Arborescent.Pillow.Geometry.Branched
