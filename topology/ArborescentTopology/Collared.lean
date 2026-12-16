import ArborescentTopology.Strands
import ArborescentTopology.ChangeRoot

/-!
# Uniformly standard ends for every marked expression
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball Raw

/-- All the changes from the horizontal tangle occur in a closed subset
of the interior. No regularity is imposed on the tangle there. -/
def Collared (A : Set Ball) : Prop :=
  ∃ K : Set Ball, IsClosed K ∧ (∀ p, pt 1 p ∉ K) ∧ ∀ x ∉ K, (x ∈ A ↔ x ∈ flat)

theorem collared_flat : Collared flat :=
  ⟨∅, isClosed_empty, fun _ => Set.notMem_empty _, fun _ _ => Iff.rfl⟩

attribute [local irreducible] pt slice embed

theorem embed_boundary (i : Bool) (x : Ball) (h : ∃ p, pt 1 p = embed i x) :
    ∃ p, pt 1 p = x := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [embed_slice, slice_boundary] at h
  rw [slice_boundary]
  rcases h with a | a | a
  · have k := congrArg Subtype.val a
    change ((bit i : ℝ) + s) / 2 = 0 at k
    exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith [(bit i).prop.1, s.prop.1]))
  · have k := congrArg Subtype.val a
    change ((bit i : ℝ) + s) / 2 = 1 at k
    exact Or.inr (Or.inl (Subtype.ext (show (s : ℝ) = 1 by linarith [(bit i).prop.2, s.prop.2])))
  exact Or.inr (Or.inr a)

theorem embed_flat (i : Bool) (x : Ball) : embed i x ∈ flat ↔ x ∈ flat := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [embed_slice, flat_iff, flat_iff]

variable {A B : Set Ball}

theorem Collared.sum (a : Collared A) (b : Collared B) : Collared (join A B) := by
  obtain ⟨K, k, f, u⟩ := a
  obtain ⟨L, l, g, v⟩ := b
  refine ⟨embed false '' K ∪ embed true '' L,
    ((embed_embedding false).continuous.isClosedMap K k).union
      ((embed_embedding true).continuous.isClosedMap L l), ?_, ?_⟩
  · rintro p (⟨x, h, e⟩ | ⟨x, h, e⟩)
    · obtain ⟨q, rfl⟩ := embed_boundary _ _ ⟨p, e.symm⟩
      exact f q h
    · obtain ⟨q, rfl⟩ := embed_boundary _ _ ⟨p, e.symm⟩
      exact g q h
  intro x h
  constructor
  · rintro (⟨y, m, rfl⟩ | ⟨y, m, rfl⟩)
    · exact (embed_flat _ _).mpr ((u y (fun t => h (.inl ⟨y, t, rfl⟩))).mp m)
    · exact (embed_flat _ _).mpr ((v y (fun t => h (.inr ⟨y, t, rfl⟩))).mp m)
  intro w
  obtain ⟨i, y, rfl⟩ := embed_onto x
  have t := (embed_flat _ _).mp w
  cases i
  · exact Or.inl ⟨y, (u y (fun m => h (.inl ⟨y, m, rfl⟩))).mpr t, rfl⟩
  · exact Or.inr ⟨y, (v y (fun m => h (.inr ⟨y, m, rfl⟩))).mpr t, rfl⟩

theorem Collared.cone (a : Collared A) (f : Boundary ≃ₜ Boundary)
    (h : f '' corners = corners) : Collared (coneMap f '' A) := by
  obtain ⟨K, k, m, u⟩ := a
  have c : Continuous (pt half) := pt_continuous.comp
    ((continuous_const (y := half)).prodMk continuous_id)
  refine ⟨coneMap f '' K ∪ Set.range (pt half),
    ((coneMap f).isClosedMap _ k).union (isCompact_range c).isClosed, ?_, ?_⟩
  · rintro p (⟨x, t, e⟩ | ⟨q, r⟩)
    · obtain ⟨q, rfl⟩ := f.surjective p
      rw [← coneMap_pt] at e
      exact m q ((coneMap f).injective e ▸ t)
    have z := (pt_eq.mp r).1
    norm_num [half, Subtype.ext_iff] at z
  intro x b
  have e : x ∈ coneMap f '' A ↔ x ∈ coneMap f '' flat := by
    obtain ⟨y, rfl⟩ := (coneMap f).surjective x
    have fmem (U : Set Ball) : coneMap f y ∈ coneMap f '' U ↔ y ∈ U := by
      constructor
      · rintro ⟨z, m, e⟩
        exact (coneMap f).injective e ▸ m
      exact fun m => ⟨_, m, rfl⟩
    rw [fmem, fmem]
    exact u _ fun z => b (.inl ⟨y, z, rfl⟩)
  have no (S : Set Boundary) : x ∉ pt half '' S := by
    rintro ⟨q, _, rfl⟩
    exact b (.inr ⟨q, rfl⟩)
  rw [e, flat, coneMap_push, h, push, push, Set.mem_union, Set.mem_union,
    or_iff_right (no _), or_iff_right (no _)]

theorem Collared.marking (a : Collared A) (g : M) (l : V) (h : g.det = 1) :
    Collared (action g l A) := by
  obtain ⟨H, _, e⟩ := marking_path ⟨g, l⟩ h
  have q : ⇑(H.atTime 1) = onSphere ⟨g, l⟩ := funext e
  rw [action, ← q, applyMap_homeo]
  exact a.cone _ (by rw [q]; exact affine_corners _ h)

theorem placed_collared {x : Expr} (a : Placed join x A) : Collared A := by
  induction x generalizing A with
  | flat =>
    rw [Placed] at a
    rw [a]
    exact collared_flat
  | turn x ih | down x ih | back x ih =>
    obtain ⟨j, D, d, rfl⟩ := a
    exact (ih d).marking _ _ (by decide)
  | sum x y i j =>
    obtain ⟨k, D, E, d, e, rfl⟩ := a
    exact ((i d).sum (j e)).marking _ _ (by decide)

theorem Collared.boundary (a : Collared A) (p : Boundary) :
    pt 1 p ∈ A ↔ pt 1 p ∈ flat := by
  obtain ⟨_, _, m, h⟩ := a
  exact h _ (m p)

theorem Collared.bound (a : Collared A) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (g : I × X → Ball) (h : Continuous g) (e : ∀ x, ∃ p, pt 1 p = g (1, x)) :
    ∃ c : I, c < 1 ∧ ∀ t : I, c < t → ∀ x, (g (t, x) ∈ A ↔ g (t, x) ∈ flat) := by
  obtain ⟨K, k, m, u⟩ := a
  let L : Set I := Prod.fst '' (g ⁻¹' K) ∪ {0}
  have l : IsCompact L := ((k.preimage h).isCompact.image continuous_fst).union isCompact_singleton
  obtain ⟨c, hc, z⟩ := l.exists_isMaxOn (show L.Nonempty from ⟨0, Or.inr rfl⟩)
    (continuousOn_id (s := L))
  refine ⟨c, lt_of_le_of_ne (show c ≤ 1 from c.prop.2) ?_, fun t ht x => u _ ?_⟩
  · intro j
    subst c
    rcases hc with ⟨⟨t, x⟩, v, r⟩ | v
    · change t = 1 at r
      subst t
      obtain ⟨p, f⟩ := e x
      exact m p (f.symm ▸ (show g (1, x) ∈ K from v))
    · exact one_ne_zero (show (1 : I) = 0 from v)
  · exact fun b => ht.not_ge (z (show t ∈ L from Or.inl ⟨(t, x), b, rfl⟩))

theorem Collared.end_strip (a : Collared A) :
    ∃ c : I, c < 1 ∧ ∀ t : I, c < t → ∀ d, (slice t d ∈ A ↔ slice t d ∈ flat) :=
  a.bound _ slice_continuous (fun d => ⟨_, (slice_end true d).symm⟩)

theorem Collared.shell (a : Collared A) :
    ∃ c : I, c < 1 ∧ ∀ t : I, c < t → ∀ p, (pt t p ∈ A ↔ pt t p ∈ flat) :=
  a.bound _ pt_continuous (fun p => ⟨p, rfl⟩)

end Jones.Arborescent.Pillow.Geometry.SumBall
