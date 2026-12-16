import ArborescentTopology.HalfSolid

/-!
# Embedding paired boundary neighborhoods in a sewn space
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball}

structure Interface (Z : Type) [TopologicalSpace Z] where
  l : Z → Torus
  r : Z → Torus
  a : IsEmbedding l
  b : IsEmbedding r

def atWall (t : Torus) : Band := (1,t)

theorem atWall_embedding : IsEmbedding atWall :=
  ((continuous_const.prodMk continuous_id : Continuous atWall).isClosedEmbedding
    fun _ _ e => congrArg Prod.snd e).isEmbedding

namespace Interface

variable (J : Interface Z) (C : TangleCover X A) (D : TangleCover Y B)

def sew : Ports Z X Y :=
  ⟨C.port ∘ J.l,D.port ∘ J.r,C.embedding.comp J.a,D.embedding.comp J.b⟩

def bands : Ports Z Band Band :=
  ⟨atWall ∘ J.l,atWall ∘ J.r,atWall_embedding.comp J.a,atWall_embedding.comp J.b⟩

variable {C D} (F : Collar C.port) (G : Collar D.port)

theorem stitch (z : Z) :
    (J.sew C D).left (F.put (J.bands.l z)) = (J.sew C D).right (G.put (J.bands.r z)) := by
  change (J.sew C D).left (F.put (1,J.l z)) = (J.sew C D).right (G.put (1,J.r z))
  rw [F.wall,G.wall]
  exact (J.sew C D).seam z

def put := J.bands.combine (f := (J.sew C D).left ∘ F.put)
  (g := (J.sew C D).right ∘ G.put) (J.stitch F G)

theorem meet (u v : Band) :
    (J.sew C D).left (F.put u) = (J.sew C D).right (G.put v) ↔
      J.bands.left u = J.bands.right v := by
  rw [J.bands.meet,(J.sew C D).meet]
  constructor
  · rintro ⟨z,l,r⟩
    exact ⟨z,F.embed.injective (l.trans (F.wall _).symm),G.embed.injective (r.trans (G.wall _).symm)⟩
  rintro ⟨z,rfl,rfl⟩
  exact ⟨z,F.wall _,G.wall _⟩

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]

theorem embedding : IsEmbedding (J.put F G) := by
  have c : Continuous (J.put F G) := J.bands.continuous_combine _
    ((J.sew C D).left_continuous.comp F.embed.continuous)
    ((J.sew C D).right_continuous.comp G.embed.continuous)
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro u v
  rcases J.bands.sides u with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases J.bands.sides v with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact fun h => congrArg J.bands.left (F.embed.injective ((J.sew C D).left_inj h))
  · exact (J.meet F G _ _).mp
  · exact fun h => ((J.meet F G _ _).mp h.symm).symm
  exact fun h => congrArg J.bands.right (G.embed.injective ((J.sew C D).right_inj h))

def Surface (J : Interface Z) (C : TangleCover X A) (D : TangleCover Y B)
    (u : (J.sew C D).Space) :=
  (∃ t, (J.sew C D).left (C.port t) = u) ∨ ∃ t, (J.sew C D).right (D.port t) = u

theorem near {u} (e : J.Surface C D u) :
    Set.range (J.put F G) ∈ 𝓝 u := by
  have l (x) (j : (J.sew C D).left x = u) : ∀ᶠ y in 𝓝 x, y ∈ Set.range F.put := by
    rcases e with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [(J.sew C D).left_inj j];exact F.near t
    obtain ⟨z,rfl,_⟩ := (J.sew C D).meet.mp j
    exact F.near (J.l z)
  have r (x) (j : (J.sew C D).right x = u) : ∀ᶠ y in 𝓝 x, y ∈ Set.range G.put := by
    rcases e with ⟨t,rfl⟩|⟨t,rfl⟩
    · obtain ⟨z,_,rfl⟩ := (J.sew C D).meet.mp j.symm
      exact G.near (J.r z)
    rw [(J.sew C D).right_inj j];exact G.near t
  filter_upwards [Periods.nearby (J.sew C D).left_continuous.isClosedMap l,
    Periods.nearby (J.sew C D).right_continuous.isClosedMap r] with y a b
  rcases (J.sew C D).sides y with ⟨x,rfl⟩|⟨x,rfl⟩
  · obtain ⟨t,rfl⟩ := a x rfl
    exact ⟨J.bands.left t,rfl⟩
  obtain ⟨t,rfl⟩ := b x rfl
  exact ⟨J.bands.right t,rfl⟩

theorem away (p : Bordered C.port) (q : Bordered D.port) {u} (e : ¬J.Surface C D u) :
    Euclidean u := by
  rcases (J.sew C D).sides u with ⟨x,rfl⟩|⟨x,rfl⟩
  · have j : x ∉ Set.range C.port := by rintro ⟨z,rfl⟩;exact e (.inl ⟨z,rfl⟩)
    have a : (J.sew C D).left x ∉ Set.range (J.sew C D).right := by
      rintro ⟨y,b⟩
      obtain ⟨z,rfl,_⟩ := (J.sew C D).meet.mp b.symm
      exact j ⟨J.l z,rfl⟩
    apply (p.inside _ j).push (J.sew C D).left_embedding
    filter_upwards [((isCompact_range (J.sew C D).right_continuous).isClosed.isOpen_compl.mem_nhds a)]
      with z d
    exact ((J.sew C D).sides z).resolve_right d
  have j : x ∉ Set.range D.port := by rintro ⟨z,rfl⟩;exact e (.inr ⟨z,rfl⟩)
  have a : (J.sew C D).right x ∉ Set.range (J.sew C D).left := by
    rintro ⟨y,b⟩
    obtain ⟨z,_,rfl⟩ := (J.sew C D).meet.mp b
    exact j ⟨J.r z,rfl⟩
  apply (q.inside _ j).push (J.sew C D).right_embedding
  filter_upwards [((isCompact_range (J.sew C D).left_continuous).isClosed.isOpen_compl.mem_nhds a)]
    with z d
  exact ((J.sew C D).sides z).resolve_left d

end Interface

end Jones.Arborescent.Pillow.Geometry.Charts
