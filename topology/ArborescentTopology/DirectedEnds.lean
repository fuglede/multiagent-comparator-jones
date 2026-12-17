import ArborescentTopology.EdgeVisits

/-!
# Incidence of a directed arc at a local crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable {e : Angle ≃ₜ K} {f : I → K} {a b r : ℝ}

theorem shifted (c : Ordered e f) (p : phase a = e.symm (f half)) :
    ∃ g : I → ℝ, Continuous g ∧ StrictMono g ∧ g half = a ∧ ∀ t, e (phase (g t)) = f t := by
  obtain ⟨g,k,l,m⟩ := c
  refine ⟨fun t => a + (g t - g half),by fun_prop,
    fun _ _ h => add_lt_add_right (sub_lt_sub_right (l h) _) _,by simp,?_⟩
  intro t
  change e (phase a + (phase (g t) - phase (g half))) = f t
  rw [p,← m half,e.symm_apply_apply,add_sub_cancel,m]

theorem coord_rises : StrictMono coord := by
  intro s t v
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (show s.val < t.val from v) (by norm_num)) _

theorem Ordered.after (c : Ordered e f) (p : phase a = e.symm (f half)) (d : a < b)
    (k : 0 < r) : ∃ t, coord t ∈ sector r true ∧ ∃ s ∈ Set.Ioo a b, e (phase s) = f t := by
  obtain ⟨g,l,h,u,v⟩ := shifted c p
  have j := nhdsGT_neBot_of_exists_gt (a := half) ⟨1,by exact_mod_cast
    (show (half:ℝ) < 1 by norm_num [half])⟩
  have q : ∀ᶠ t in 𝓝 half, coord t < r ∧ g t < b :=
    ((show Continuous coord by unfold coord;fun_prop).continuousAt.eventually
      (gt_mem_nhds (coord_half ▸ k : coord half < r))).and
      (l.continuousAt.eventually (gt_mem_nhds (u ▸ d : g half < b)))
  obtain ⟨t,⟨w,z⟩,s⟩ := ((q.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi half))).exists
  exact ⟨t,⟨coord_half ▸ coord_rises s,w⟩,g t,⟨u ▸ h s,z⟩,v _⟩

theorem Ordered.before (c : Ordered e f) (p : phase b = e.symm (f half)) (d : a < b)
    (k : 0 < r) : ∃ t, coord t ∈ sector r false ∧ ∃ s ∈ Set.Ioo a b, e (phase s) = f t := by
  obtain ⟨g,l,h,u,v⟩ := shifted c p
  have j := nhdsLT_neBot_of_exists_lt (a := half) ⟨0,by exact_mod_cast
    (show (0:ℝ) < half by norm_num [half])⟩
  have q : ∀ᶠ t in 𝓝 half, -r < coord t ∧ a < g t :=
    ((show Continuous coord by unfold coord;fun_prop).continuousAt.eventually
      (lt_mem_nhds (coord_half ▸ neg_neg_of_pos k : -r < coord half))).and
      (l.continuousAt.eventually (lt_mem_nhds (u ▸ d : a < g half)))
  obtain ⟨t,⟨w,z⟩,s⟩ := ((q.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Iio half))).exists
  exact ⟨t,⟨w,coord_half ▸ coord_rises s⟩,g t,⟨z,u ▸ h s⟩,v _⟩

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
