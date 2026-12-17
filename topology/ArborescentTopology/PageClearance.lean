import ArborescentTopology.MovingSet

/-!
# Uniform room for all strands throughout an interval
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

theorem uniform_open {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {p : X → Y → Prop} {x : X} (o : IsOpen {z : X × Y | p z.1 z.2}) (a : ∀ y, p x y) :
    ∀ᶠ u in 𝓝 x, ∀ y, p u y := by
  obtain ⟨U,_,c,_,b,d,h⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) isCompact_univ o
    (by rintro ⟨_,y⟩ ⟨rfl,_⟩;exact a y)
  filter_upwards [c.mem_nhds (b (Set.mem_singleton _))] with u hu y
  exact h (show (u,y) ∈ _ ×ˢ _ from ⟨hu,d (Set.mem_univ _)⟩)

theorem inside_iff {x : Plane} : SumBall.norm x < 1 ↔ |x.1| + 2 * |x.2| < 2 := by
  unfold SumBall.norm
  constructor <;> intro <;> linarith

theorem interior_dist {x a : Plane} {r : ℝ} (k : SumBall.norm a + 2*r < 1)
    (u : dist x a < r) : SumBall.norm x < 1 := by
  rw [Prod.dist_eq,max_lt_iff] at u
  unfold SumBall.norm at k ⊢
  have p := dist_triangle x.1 a.1 0
  have q := dist_triangle x.2 a.2 0
  simp only [Real.dist_eq,sub_zero] at p q u
  linarith [u.1,u.2,abs_nonneg (x.1-a.1)]

variable {N : Type}

structure Clear (r : ℝ) (f : N → Plane)  : Prop extends Separate r f where
  room : ∀ i, SumBall.norm (f i) + 2*r < 1

structure Tracks (f : I → N → Plane) : Prop where
  cont : ∀ i, Continuous fun t => f t i
  inside : ∀ t i, SumBall.norm (f t i) < 1
  inj : ∀ t, Function.Injective (f t)

variable {f : I → N → Plane}

theorem Tracks.clear [Finite N] (a : Tracks f) : ∃ r : ℝ, ∀ t, Clear r (f t) := by
  have c : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, i ≠ j → ∀ t, 2*r < dist (f t i) (f t j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases v : i = j
    · simp [v]
    simp only [v,ne_eq,not_false_eq_true,true_implies]
    apply uniform_open
    · exact isOpen_lt (continuous_const.mul continuous_fst)
        (((a.cont i).comp continuous_snd).dist ((a.cont j).comp continuous_snd))
    intro t
    rw [mul_zero]
    exact dist_pos.mpr ((a.inj t).ne v)
  have d : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i t, SumBall.norm (f t i) + 2*r < 1 := by
    refine eventually_all.mpr fun i => ?_
    apply uniform_open
    · have h := (a.cont i).comp (continuous_snd (X := ℝ) (Y := I))
      unfold SumBall.norm
      exact isOpen_lt (Continuous.add (Continuous.div_const
        (h.fst.abs.add (continuous_const.mul h.snd.abs)) _) (continuous_const.mul continuous_fst))
        continuous_const
    exact fun t => by simpa using a.inside t i
  obtain ⟨r,⟨h,k⟩,l⟩ := (((c.and d).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)).exists
  exact ⟨r,fun t => ⟨⟨l,fun i j v => (h i j v t).le⟩,fun i => k i t⟩⟩

end Jones.Arborescent.Pillow.Geometry.Weave
