import ArborescentTopology.ExitLegs

/-!
# Drawing a standard four-arm crossing inside arbitrarily small neighborhoods
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {f : ℝ → Plane} {d t : ℝ} {Q : Plane → Plane} {U : Set Plane}

open Flatten

theorem initial {P : ℝ → Prop} (p : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ t ∈ Ioc 0 d, P t := by
  obtain ⟨b,k,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp p
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < b from k))] with d l t h
  exact v ⟨h.1,h.2.trans_lt l⟩

theorem local_radial (h : Continuous f) (p : f 0 = x) (q : U ∈ 𝓝 x)
    (k : ∀ᶠ t in 𝓝[>] (0:ℝ), Q (f t) ≠ 0 ∧ arg (Q (f t)) = v) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Radial Q x f d v U := by
  have b : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ U := (h.tendsto 0).eventually (by rwa [p])
  filter_upwards [self_mem_nhdsWithin,initial k,
    initial (eventually_nhdsWithin_of_eventually_nhds b)] with d m c t
  refine ⟨h,p,m,?_,c⟩
  intro s j
  rcases j.1.eq_or_lt with rfl|u
  · exact b.self_of_nhds
  exact t _ ⟨u,j.2⟩

variable {F : Angle → Space} {m : Bool → Angle}

theorem junction (c : Continuous F) (h : Positive Q x) (j : ∀ b, (F (m b)).1 = x)
    (p : ∀ b, Directed Q F (m b) b) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T B,
      Star x (along F m) axes d r T B := by
  obtain ⟨U,u,l⟩ := h.2.2.1
  have k : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i,
      Radial Q x (along F m i) d ((arg ∘ axes) i) U := by
    refine eventually_all.mpr fun i => local_radial (along_cont c m i) ?_ u
      (along_axis (k:=i) (p i.1))
    rw [along,point_zero,j]
  filter_upwards [k] with d b
  filter_upwards [radial_exits h u l axes_distinct b] with r a
  obtain ⟨T,W,w⟩ := a
  exact ⟨T,_,w.star axes_ne⟩

theorem charted_star {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}
    (h : Charted F m s) (i : Fin n) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T B,
      Star (F (m (i,false))).1 (along F (fun b => m (i,b))) axes d r T B := by
  obtain ⟨Q,t,l⟩ := h.axes i
  exact junction h.cont t (by intro b;cases b;exact rfl;exact (h.crosses i).symm) l

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
