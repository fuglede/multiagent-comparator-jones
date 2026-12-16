import ArborescentTopology.Outlook

/-!
# Regular projections of closed diagrams on the two-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Three

attribute [local irreducible] Ball.pt wedge hem frame Three.round

/-- All fibres are counted in three-space on the level set gauge = 1.
The local charts are the two open faces of the square bipyramid. -/
def LocalCrossing (K : Set RoundThree) (p : Space) :=
  p.2 ≠ 0 ∧ Transverse (fun x => (view x).1)
    {x | x ∈ K ∧ 0 ≤ (view x).2 * p.2} p.1

structure Projection (K : Set RoundThree) (n : ℕ) : Prop where
  poles : ∀ x ∈ K, 0 < gauge (dropHeight x.val)
  count : (doubles view K).encard = n
  binary : Binary view K
  transverse : ∀ p ∈ doubles view K, LocalCrossing K p

theorem Projection.unit {K : Set RoundThree} {n : ℕ} (a : Projection K n) (x) (h : x ∈ K) :
    gauge (view x) = 1 := view_unit _ (a.poles x h)

theorem Projection.union {K L : Set RoundThree} {n m : ℕ}
    (a : Projection K n) (b : Projection L m) (h : Clean view K L) :
    Projection (K ∪ L) (n+m) := by
  constructor
  · rintro x (k|k)
    · exact a.poles x k
    · exact b.poles x k
  · rw [h.doubles_union, Set.encard_union_eq h.disjoint, a.count, b.count, Nat.cast_add]
  · exact h.binary a.binary b.binary
  · rw [h.doubles_union]
    rintro p (k|k)
    · exact ⟨(a.transverse _ k).1, (a.transverse _ k).2.mono
        (fun _ t => ⟨Or.inl t.1, t.2⟩)⟩
    · exact ⟨(b.transverse _ k).1, (b.transverse _ k).2.mono
        (fun _ t => ⟨Or.inr t.1, t.2⟩)⟩

theorem gap_nonneg (x : Ball) : 0 ≤ gap (xy x) := (abs_nonneg _).trans (bound x)

theorem double_gap {A : Set Ball} {p : Plane} (h : p ∈ doubles xy A) : 0 < gap p := by
  obtain ⟨x, _, y, _, d, rfl, e⟩ := h
  exact (gap_nonneg x).lt_of_ne (fun t => d (edge_unique e.symm t.symm))

theorem face_projection {A : Set Ball} {n : ℕ} (h : Regular A n) (i : Bool) :
    Projection (showAt i '' A) n := by
  have e (x) (a : x ∈ A) := showAt_view i (h.thin x a)
  have f := sheet_injective i
  have k := doubles_image (showAt_injective i) (Set.injOn_of_injective f) e
  constructor
  · rintro _ ⟨x, a, rfl⟩
    exact defined i (h.thin _ a)
  · rw [k, f.encard_image, h.count]
  · exact h.binary.image (Set.injOn_of_injective f) e
  · rw [k]
    rintro _ ⟨p, hp, rfl⟩
    have r := double_gap hp
    obtain ⟨H, u, z, d, b, j⟩ := h.transverse p hp
    refine ⟨by cases i <;> simp [sheet, Disk.side, r.ne'], H.trans squareMap.symm,
      fun s => showAt i ∘ u s, congrArg squareMap.symm z, (showAt_injective i).ne d,
      fun s => (showAt_continuous i).comp (b s), ?_⟩
    intro s t
    obtain ⟨l, m⟩ := j s t
    refine ⟨⟨⟨_, l, rfl⟩, ?_⟩, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [e _ l]
      cases i <;> simp only [sheet, Disk.side, Bool.false_eq_true, ite_false, ite_true,
        neg_mul_neg] <;> exact mul_nonneg (gap_nonneg _) r.le
    · change (view (showAt i (u s t))).1 = _
      rw [e _ l, m]
      rfl

theorem regular_closure {A B : Set Ball} {n m : ℕ} (a : Regular A n) (b : Regular B m) :
    ∃ K, Ambient (Three.round '' link A B) K ∧ Projection K (n+m) := by
  have h := link_relative (A := A) (B := B) (Relative.of_fixed _ frame_fixed rfl)
    (Relative.of_fixed _ frame_fixed rfl)
  refine ⟨_, ?_, (face_projection a false).union (face_projection b true) (clean_close a b)⟩
  have k := h.transport Three.round
  simp only [link, Set.image_union, Set.image_image] at k ⊢
  exact k

def HasProjection (K : Set RoundThree) (n : ℕ) :=
  ∃ L, Ambient K L ∧ Projection L n

theorem HasProjection.pre {K L : Set RoundThree} {n : ℕ} (h : HasProjection L n)
    (a : Ambient K L) : HasProjection K n := by
  obtain ⟨M, b, c⟩ := h
  exact ⟨M, a.trans b, c⟩

theorem closed_projection (d e : Diagram) : HasProjection (d.close e) (d.count + e.count) := by
  obtain ⟨A, h, a⟩ := open_projection d
  obtain ⟨B, k, b⟩ := open_projection e
  exact HasProjection.pre (regular_closure a b.reflect_input)
    ((numerator_relative h k).transport Three.round)

theorem presented_projection {K : Set RoundThree} (P : Diagram.Presentation K) :
    HasProjection K (P.left.count + P.right.count) :=
  (closed_projection _ _).pre P.realizes

end Jones.Arborescent.Pillow.Geometry.Screen
