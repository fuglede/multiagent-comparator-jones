import ArborescentTopology.Rational

/-!
# Properly embedded arcs in the round ball

Parametrize each component by going radially inward, following one
of the horizontal intervals at radius 1/2, then going radially out.
The two intervals are embedded simultaneously. The preimage of the
boundary is exactly their four endpoints.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ball

open Topology unitInterval

def alongArc (t : I) : I :=
  ⟨max 0 (min 1 (3 * (t : ℝ) - 1)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

def depth (t : I) : I :=
  ⟨max (1 / 2) (max (1 - 3 * (t : ℝ) / 2) ((3 * (t : ℝ) - 1) / 2)),
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _),
    max_le (by norm_num) (max_le (by linarith [t.prop.1]) (by linarith [t.prop.2]))⟩

theorem depth_ne (t : I) : depth t ≠ 0 := by
  intro h
  have a : (1 / 2 : ℝ) ≤ depth t := le_max_left _ _
  rw [h] at a
  norm_num at a

private theorem decode {s t : I} (d : depth s = depth t) (u : alongArc s = alongArc t) :
    s = t := by
  apply Subtype.ext
  have a := congrArg Subtype.val d
  have b := congrArg Subtype.val u
  simp only [depth, alongArc, max_def, min_def] at a b
  grind

theorem depth_one (t : I) : depth t = 1 ↔ t = 0 ∨ t = 1 := by
  have := t.prop.1
  have := t.prop.2
  simp only [depth, Subtype.ext_iff, max_def]
  change _ = (1 : ℝ) ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1
  grind

private theorem path_cases (t : I) :
    depth t = Patch.half ∨ (Patch.half ≤ depth t ∧ ∃ i, alongArc t = bit i) := by
  rcases le_or_gt (3 * (t : ℝ)) 1 with h | h
  · right
    refine ⟨show (1 / 2 : ℝ) ≤ depth t from le_max_left _ _, false, Subtype.ext ?_⟩
    change max 0 (min 1 (3 * (t : ℝ) - 1)) = 0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rcases le_or_gt (3 * (t : ℝ)) 2 with k | k
  · left
    exact Subtype.ext (max_eq_left (max_le (by linarith) (by linarith)))
  right
  refine ⟨show (1 / 2 : ℝ) ≤ depth t from le_max_left _ _, true, Subtype.ext ?_⟩
  change max 0 (min 1 (3 * (t : ℝ) - 1)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem mid (s : I) : ∃ t, depth t = Patch.half ∧ alongArc t = s := by
  refine ⟨⟨((s : ℝ) + 1) / 3, by constructor <;> linarith [s.prop.1, s.prop.2]⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [depth, Patch.half]
    exact max_eq_left (max_le (by linarith [s.prop.1]) (by linarith [s.prop.2]))
  · simp only [alongArc]
    rw [show 3 * (((s : ℝ) + 1) / 3) - 1 = s by ring, min_eq_right s.prop.2,
      max_eq_right s.prop.1]

private theorem outer {r : I} (h : Patch.half ≤ r) (i : Bool) :
    ∃ t, depth t = r ∧ alongArc t = bit i := by
  change (1 / 2 : ℝ) ≤ r at h
  have a := r.prop.2
  cases i
  · refine ⟨⟨2 * (1 - (r : ℝ)) / 3, by constructor <;> linarith⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp only [depth, max_def]
      grind
    · simp [alongArc, bit, max_def, min_def]
      grind
  · refine ⟨⟨(2 * (r : ℝ) + 1) / 3, by constructor <;> linarith⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp only [depth, max_def]
      grind
    · simp [alongArc, bit, max_def, min_def]
      grind

def pair (f : Boundary ≃ₜ Boundary) (z : Bool × I) : Ball :=
  pt (depth z.2) (f (horizontal z.1 (alongArc z.2)))

attribute [local irreducible] pt

theorem pair_embedding (f : Boundary ≃ₜ Boundary) : IsEmbedding (pair f) := by
  have c : Continuous (pair f) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have d : Continuous depth := by apply Continuous.subtype_mk; fun_prop
    have a : Continuous alongArc := by apply Continuous.subtype_mk; fun_prop
    exact pt_continuous.comp (d.prodMk (f.continuous.comp
      ((horizontal_embedding i).continuous.comp a)))
  apply (c.isClosedEmbedding ?_).isEmbedding
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  obtain ⟨e, l | r⟩ := pt_eq.mp h
  · exact False.elim (depth_ne s l)
  have p := horizontal_eq.mp (f.injective r)
  exact Prod.ext p.2 (decode e p.1)

theorem pair_range (f : Boundary ≃ₜ Boundary) : Set.range (pair f) = mapped f := by
  rw [mapped, horizontal_lines]
  ext x
  constructor
  · rintro ⟨⟨b, t⟩, rfl⟩
    rcases path_cases t with h | ⟨d, i, e⟩
    · exact Or.inl ⟨_, ⟨_, ⟨b, alongArc t, rfl⟩, rfl⟩, by simp only [pair, h]⟩
    · have a : horizontal b (alongArc t) ∈ corners := by
        rw [e]
        exact (marked_iff _).mpr ⟨(i, b), rfl⟩
      exact Or.inr ⟨depth t, d, _, ⟨_, a, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨_, ⟨b, s, rfl⟩, rfl⟩, rfl⟩ | ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩)
    · obtain ⟨t, h, k⟩ := mid s
      exact ⟨(b, t), by simp only [pair, h, k]⟩
    · obtain ⟨⟨i, b⟩, rfl⟩ := (marked_iff p).mp hp
      obtain ⟨t, h, k⟩ := outer hr i
      exact ⟨(b, t), by simp only [pair, h, k]; rfl⟩

theorem pair_boundary (f : Boundary ≃ₜ Boundary) (b : Bool) (t : I) :
    squares (pair f (b, t)).val = 1 ↔ t = 0 ∨ t = 1 := by
  rw [boundary, ← depth_one]
  constructor
  · rintro ⟨p, h⟩
    exact (pt_eq.mp h).1.symm
  · intro h
    exact ⟨f (horizontal b (alongArc t)), by simp only [pair, h]⟩

def TwoArcs (S : Set Ball) : Prop :=
  (∃ f : Bool × I → Ball, IsEmbedding f ∧ Set.range f = S ∧
    ∀ b t, squares (f (b, t)).val = 1 ↔ t = 0 ∨ t = 1) ∧
  ∀ p : Boundary, pt 1 p ∈ S ↔ Path.Corner p

theorem mapped_arcs (f : Boundary ≃ₜ Boundary) (h : f '' corners = corners) :
    TwoArcs (mapped f) := by
  refine ⟨⟨pair f, pair_embedding f, pair_range f, pair_boundary f⟩, fun p => ?_⟩
  rw [mapped, h]
  constructor
  · rintro (⟨q, _, e⟩ | ⟨r, _, q, k, e⟩)
    · have : Patch.half = 1 := (pt_eq.mp e).1
      have := congrArg Subtype.val this
      norm_num [Patch.half] at this
    · obtain ⟨rfl, a | a⟩ := pt_eq.mp e
      · exact False.elim (one_ne_zero a)
      · exact a ▸ k
  · intro k
    exact Or.inr ⟨1, le_top, p, k, rfl⟩

theorem drawing_corners (d : M.Drawing) (t : I) :
    (drawing d).atTime t '' corners = corners := by
  have r := drawing_realizes d
  have e : Set.EqOn ((drawing d).atTime t) (onSphere (drawn Path.S Path.T d)) corners :=
    fun p h => (drawing_marked d h t).trans (starts_at r p)
  rw [Set.EqOn.image_eq e]
  exact affine_corners _ d.word.unimodular

theorem rational_arcs (x : Raw.Expr) (h : x.box) : TwoArcs (rational x h) := by
  rw [rational, ← plain]
  exact mapped_arcs _ (drawing_corners _ _)

theorem slope_arcs (x : Raw.Expr) (h : x.box) : TwoArcs (slope x.vec) := by
  obtain ⟨H, _, fixed, e⟩ := rational_slope x h
  obtain ⟨⟨f, a, b, d⟩, k⟩ := rational_arcs x h
  rw [← e]
  refine ⟨⟨(H.atTime 1) ∘ f, (H.atTime 1).isEmbedding.comp a, ?_, ?_⟩, ?_⟩
  · rw [Set.range_comp, b]
  · intro j t
    rw [← d, boundary, boundary]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, (H.atTime 1).injective ((fixed _ _).trans hp)⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, (fixed _ _).symm.trans (congrArg (H.atTime 1) hp)⟩
  · intro p
    rw [← k]
    constructor
    · rintro ⟨q, hq, eq⟩
      obtain rfl := (H.atTime 1).injective (eq.trans (fixed 1 p).symm)
      exact hq
    · exact fun hp => ⟨_, hp, fixed 1 p⟩

/-- Every derivable rational move acts on two properly embedded arcs
by an ambient isotopy fixing the whole sphere. -/
theorem rational_move {x y : Raw.Expr} (hx : x.box) (hy : y.box) (e : Raw.Moves.Move x y) :
    TwoArcs (rational x hx) ∧ TwoArcs (rational y hy) ∧
    Relative (rational x hx) (rational y hy) :=
  ⟨rational_arcs x hx, rational_arcs y hy, move_relative hx hy e⟩

end Jones.Arborescent.Pillow.Geometry.Ball
