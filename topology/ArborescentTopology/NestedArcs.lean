import ArborescentTopology.MotionBounds

/-!
# Nested intervals and balls for all coincidences of nearby maps
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {F : T → Source → X} {G H : Source → X} {z y : Source} {r s b a ε : ℝ}

theorem arc_injective (z : Source) (h : s < 1) : InjOn (shift z) (Icc (-s) s) := by
  intro u p v q e
  have t : phase u = phase v := add_left_cancel (congrArg Prod.snd e)
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (show u ∈ Ioc (-1:ℝ) (-1+2) from ⟨by linarith [p.1],by linarith [p.2]⟩)
    ⟨by linarith [q.1],by linarith [q.2]⟩).mp t

theorem arc_compact (z : Source) (s) : IsCompact (arc z s) :=
  isCompact_Icc.image (shift_continuous.comp (continuous_const.prodMk continuous_id))

theorem inside_arc (z : Source) (s) : inside z s ⊆ arc z s := image_mono Ioo_subset_Icc_self

theorem arc_nest (z : Source) (p : s < a) : arc z s ⊆ inside z a :=
  image_mono (Icc_subset_Ioo (neg_lt_neg p) p)

theorem inside_open (z : Source) (s) : IsOpen (inside z s) :=
  interior_arc.preimage (continuous_const.prodMk continuous_id)

theorem arc_component (p : y ∈ arc z s) : y.1 = z.1 := by obtain ⟨_,_,rfl⟩ := p;rfl

/-- At each step all points in the smaller closed ball come from
one interval, and its entire image lies in the next open ball. -/
def Step (G : Source → X) (r s b : ℝ) :=
  ∀ z, (G ⁻¹' Metric.closedBall (G z) b ⊆ inside z s) ∧
    (G '' arc z s ⊆ Metric.ball (G z) r)

theorem moved (p : Close G H ε) (z y) :
    dist (H z) (H y) < dist (G z) (G y) + 2*ε :=
  (dist_triangle4_left _ _ _ _).trans_lt (by linarith [p z,p y])

theorem Close.reverse (p : Close G H ε) : Close H G ε := fun z => by rw [dist_comm];exact p z

theorem Close.weaken (p : Close G H ε) (w : ε ≤ a) : Close G H a :=
  fun z => (p z).trans_le w

theorem Embedded.step (h : Embedded F) (p : 0 < r) (q : 0 < a) :
    ∃ b s ε : ℝ, b ∈ Ioo 0 r ∧ s ∈ Ioo 0 a ∧ 0 < ε ∧
      ∀ t G, Close (F t) G ε → Step G r s b := by
  obtain ⟨l,u,v⟩ := h.forward (show 0 < r/2 by linarith)
  let s := min l (a/2)
  have w : 0 < s := lt_min u (by linarith)
  obtain ⟨d,j,k⟩ := h.backward w
  let b := min (d/2) (r/2)
  have g : 0 < b := lt_min (by linarith) (by linarith)
  refine ⟨b,s,b/4,⟨g,(min_le_right ..).trans_lt (by linarith)⟩,
    ⟨w,(min_le_right ..).trans_lt (by linarith)⟩,by linarith,?_⟩
  intro t G c z
  constructor
  · intro y x
    have e : dist (G z) (G y) ≤ b := (dist_comm _ _).trans_le (Metric.mem_closedBall.mp x)
    exact k t z y (by linarith [moved c.reverse z y,show b ≤ d/2 from min_le_left ..])
  rintro _ ⟨y,x,rfl⟩
  have m : s ≤ l := min_le_left ..
  have e : y ∈ arc z l := image_mono (Icc_subset_Icc (neg_le_neg m) m) x
  rw [Metric.mem_ball,dist_comm]
  linarith [moved c z y,v t z y e,show b ≤ r/2 from min_le_right ..]

inductive Nested (Ω : Set (Source → X)) : ℕ → ℝ → ℝ → Prop
  | start {r a : ℝ} : 0 < r → 0 < a → Nested Ω 0 r a
  | grow {n : ℕ} {r a b s : ℝ} : b ∈ Ioo 0 r → s ∈ Ioo 0 a →
      (∀ G ∈ Ω, Step G r s b) → Nested Ω n b s → Nested Ω (n+1) r a

theorem Nested.mono {Ω Θ : Set (Source → X)} {n}
    (h : Nested Ω n r s) (j : Θ ⊆ Ω) : Nested Θ n r s := by
  induction h with
  | start a b => exact .start a b
  | grow a b t _ ih => exact .grow a b (fun G g => t G (j g)) ih

theorem Embedded.nested (h : Embedded F) (p : 0 < r) (q : 0 < a) (n) :
    ∃ ε : ℝ, 0 < ε ∧ Nested {G | ∃ t, Close (F t) G ε} n r a := by
  induction n generalizing r a with
  | zero => exact ⟨1,one_pos,.start p q⟩
  | succ n ih =>
    obtain ⟨b,s,u,j,k,l,v⟩ := h.step p q
    obtain ⟨w,d,e⟩ := ih j.1 k.1
    refine ⟨min u w,lt_min l d,.grow j k ?_ (e.mono ?_)⟩
    · rintro G ⟨t,c⟩
      exact v t G (c.weaken (min_le_left ..))
    rintro G ⟨t,c⟩
    exact ⟨t,c.weaken (min_le_right ..)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
