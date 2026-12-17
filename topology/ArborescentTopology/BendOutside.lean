import ArborescentTopology.BendWindow

/-!
# A small diamond misses the compact complement of the visit intervals
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

def outside (z : α → Angle) (d : ℝ) :=
  {a : Angle | ∀ i u, |u| < d → z i + phase u ≠ a}

theorem outside_closed (z : α → Angle) (d : ℝ) : IsClosed (outside z d) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro a k
  simp only [mem_compl_iff,outside,mem_ofPred_eq,not_forall,not_ne_iff] at k
  obtain ⟨i,u,l,rfl⟩ := k
  have v := ((Homeomorph.addLeft (z i)).isOpenMap.comp phase_quotient.isOpenMap).image_mem_nhds
    ((isOpen_lt continuous_id.abs (continuous_const (y:=d))).mem_nhds l)
  exact mem_of_superset v (by rintro _ ⟨y,h,rfl⟩ p;exact p i y h rfl)

theorem Windows.center (w : Windows z m d) (i) : z i ∉ outside z d := by
  intro k
  exact k i 0 (by simpa using w.pos) (by simp [show phase 0 = 0 from rfl])

theorem Windows.diamond (w : Windows z m d) (c : Continuous F)
    (h : ∀ a, (F a).1 = x → a ∈ range z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ outside z d, r < SumBall.norm ((F a).1 - x) := by
  have l : Continuous (fun u => SumBall.norm ((F u).1 - x)) :=
    radius_cont.comp (c.fst.sub continuous_const)
  have g : ∀ a ∈ outside z d, 0 < SumBall.norm ((F a).1 - x) := by
    intro a k
    apply Winding.norm_pos
    intro e
    obtain ⟨i,rfl⟩ := h a (sub_eq_zero.mp e)
    exact w.center i k
  obtain ⟨b,v,u⟩ := (outside_closed z d).isCompact.exists_forall_le' l.continuousOn g
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds v)] with r p a k
  exact p.trans_le (u a k)

theorem Windows.unique (w : Windows z m d) (l : |u| ≤ d) (k : |v| ≤ d)
    (e : z i + phase u = z j + phase v) : i = j ∧ u = v := by
  have q := w.split _ _ _ _ l k e
  subst j
  have h : Icc (-d) d ⊆ Ioc (-1:ℝ) (-1+2) :=
    Icc_subset_Ioc (by linarith [w.short]) (by linarith [w.short])
  exact ⟨rfl,(AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (h (abs_le.mp l)) (h (abs_le.mp k))).mp (add_left_cancel e)⟩

theorem Windows.mark (w : Windows z m d) (l : |u| ≤ d) {k}
    (e : z i + phase u = m k) : u = 0 := by
  have a : m k = z i + phase 0 := by
    rw [show phase 0 = 0 from rfl,add_zero,w.clear i k _ l e]
  exact (w.unique l (by simpa using w.pos.le) (e.trans a)).2

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
