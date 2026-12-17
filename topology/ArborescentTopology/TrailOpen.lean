import ArborescentTopology.TrailTrim

/-!
# Propagation of diagonal reachability through a connected open region
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def corner (x y : Plane) : Plane :=
  x + ((y.1-x.1+y.2-x.2)/2,(y.1-x.1+y.2-x.2)/2)

theorem corner_cont : Continuous (fun p : Plane × Plane => corner p.1 p.2) := by
  unfold corner;fun_prop

theorem corner_self (x) : corner x x = x := by ext <;> simp [corner]

theorem corner_first (x y) : Slant (corner x y - x) := by
  rw [corner,add_sub_cancel_left]
  exact Or.inl rfl

theorem corner_last (x y) : Slant (y - corner x y) := by
  right
  simp only [corner,Prod.snd_sub,Prod.fst_sub,Prod.fst_add,Prod.snd_add]
  ring

structure Joinable (U : Set Plane) (x y : Plane) : Prop where
  via : ∃ z ∈ U, Link U x z ∧ Link U z y

theorem Joinable.symm (h : Joinable U x y) : Joinable U y x := by
  obtain ⟨z,k,a,b⟩ := h.via
  exact ⟨z,k,b.reverse,a.reverse⟩

theorem Joinable.iff (h : Joinable U x y) (a : x ∈ U) (b : y ∈ U) (w : Plane) :
    Reaches U w x ↔ Reaches U w y := by
  obtain ⟨z,k,c,d⟩ := h.via
  exact ⟨fun p => (p.step a c).step k d,fun p => (p.step b d.reverse).step k c.reverse⟩

theorem nearby (o : IsOpen U) (a : x ∈ U) :
    ∀ᶠ y in 𝓝 x, Joinable U x y := by
  obtain ⟨r,k,l⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds a)
  have f : Continuous (corner x) := corner_cont.comp (continuous_const.prodMk continuous_id)
  have g := f.tendsto x
  rw [corner_self] at g
  have b := Metric.ball_mem_nhds x k
  filter_upwards [b,g b] with y h v
  refine ⟨_,l v,⟨corner_first x y,fun t p => ?_⟩,⟨corner_last x y,fun t p => ?_⟩⟩
  · exact l ((convex_ball x r).add_smul_sub_mem (Metric.mem_ball_self k) v
      (Ioo_subset_Icc_self p))
  exact l ((convex_ball x r).add_smul_sub_mem v h (Ioo_subset_Icc_self p))

theorem propagate (o : IsOpen U) (c : IsPreconnected V) (b : V ⊆ U)
    (a : x ∈ V) (k : y ∈ V) (p : Reaches U z x) : Reaches U z y := by
  have m (P : Prop → Prop) : IsOpen {w | w ∈ U ∧ P (Reaches U z w)} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨h,t⟩
    filter_upwards [o.mem_nhds h,nearby o h] with w l g
    exact ⟨l,by rwa [← g.iff h l]⟩
  have v := c.subset_left_of_subset_union (m id) (m Not)
    (disjoint_left.mpr fun _ l q => q.2 l.2) (fun u h => by
      by_cases j : Reaches U z u
      · exact Or.inl ⟨b h,j⟩
      exact Or.inr ⟨b h,j⟩) ⟨x,a,b a,p⟩
  exact (v k).2

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
