import ArborescentTopology.Longitude

/-!
# All primitive solid-torus fillings with their embedded cores and boundary disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Ball Patch

attribute [local instance] Branched.two_pos

structure Cap (v : V) where
  cover : TangleCover Solid (slope v)
  meridian : Meridian cover.port v
  profile : Profile cover.port v
  wall_eq : Set.range cover.port = Set.range wall

theorem cap_mark (g : M.Marking) (t : g.linearPart.det = 1) :
    Nonempty (Cap (g.linearPart.act ⟨1,0⟩)) := by
  have e : action g.linearPart g.offset flat = slope (g.linearPart.act ⟨1,0⟩) :=
    action_slope _ _ _ t
  have u : Relative (action g.linearPart g.offset flat) (slope (g.linearPart.act ⟨1,0⟩)) := by
    rw [e];exact .refl _
  obtain ⟨C,c⟩ := (standard.marked g t).relative u
  refine ⟨⟨C,?_,?_,?_⟩⟩
  · rw [c]; exact rechart_meridian g t
  · rw [c]; exact standard_profile.mark g t
  rw [c]
  change Set.range (wall ∘ (rechart g t).symm) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr (rechart g t).symm.surjective,Set.image_univ]

theorem Primitive.cap {v : V} (p : Primitive v) : Nonempty (Cap v) := by
  obtain ⟨a,b,t⟩ := p
  let g : M.Marking := ⟨⟨v.q,-b,v.p,a⟩,⟨0,0⟩⟩
  have e : g.linearPart.act ⟨1,0⟩ = v := by apply V.eq <;> simp [g,M.act]
  rw [← e]
  exact cap_mark _ (by simp only [g,M.det];grind)

def central : Diamond := ⟨(0,0),by norm_num⟩
def core (t : Angle) : Solid := (central,t)

theorem core_embedding : IsEmbedding core :=
  ((continuous_const.prodMk continuous_id : Continuous core).isClosedEmbedding
    fun _ _ e => congrArg Prod.snd e).isEmbedding

theorem core_inside (t : Angle) : core t ∉ Set.range wall := by
  rintro ⟨z,e⟩
  have h := (rim_boundary central).mpr ⟨z.1,congrArg Prod.fst e⟩
  norm_num [central,SumBall.norm] at h

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {A : Set Ball} (C : TangleCover X A) {v : V} (B : Cap v)

abbrev filled := filling C B.cover

omit [CompactSpace X] [T2Space X] in
theorem exterior :
    (Set.range (filled C B).left)ᶜ = (filled C B).right '' (Set.range wall)ᶜ := by
  ext z
  constructor
  · intro j
    rcases (filled C B).sides z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (j ⟨x,rfl⟩).elim
    exact ⟨y,fun e => j ((meets_left C B.cover y).mpr (B.wall_eq.symm ▸ e)),rfl⟩
  rintro ⟨y,k,rfl⟩ h
  exact k (B.wall_eq ▸ (meets_left C B.cover y).mp h)

theorem core_neighborhood :
    IsEmbedding ((filled C B).right ∘ core) ∧
    IsOpen ((filled C B).right '' (Set.range wall)ᶜ) ∧
    Set.range ((filled C B).right ∘ core) ⊆ (filled C B).right '' (Set.range wall)ᶜ := by
  refine ⟨(filled C B).right_embedding.comp core_embedding,?_,?_⟩
  · rw [← exterior]
    exact (isCompact_range (filled C B).left_continuous).isClosed.isOpen_compl
  rintro _ ⟨t,rfl⟩
  exact ⟨_,core_inside t,rfl⟩

theorem cap_disk (k : V) :
    ∃ (E : Diamond → (filled C B).Space) (w : ℤ), IsEmbedding E ∧
      (∀ x, E x ∈ Set.range (filled C B).left ↔ SumBall.norm x.val = 1) ∧
      ∀ t : ℝ, E (rim (phase t)) =
        (filled C B).left (C.port (line (v.dual.sign (-1)) (reflection.move k) (t+w))) :=
  filling_disk C B.cover B.meridian k

end Jones.Arborescent.Pillow.Geometry.Periods
