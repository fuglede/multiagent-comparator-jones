import ArborescentTopology.FillPlane

/-!
# Filling bounded regions preserves injective projection of a connected plane set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {A B H K : Set Plane}

theorem Filled.minimal (a : Filled A H) (k : IsCompact K) (c : IsConnected Kᶜ)
    (s : A ⊆ K) : H ⊆ K := by
  intro x h
  by_contra v
  have t : Kᶜ ⊆ H := avoid_rim a.compact.isClosed c.isPreconnected
    (disjoint_left.mpr (fun _ m n => m (s (a.rim n)))) ⟨x,v,h⟩
  exact (k.union a.compact).ne_univ (eq_univ_of_forall (fun _ =>
    or_iff_not_imp_left.mpr (fun w => t w)))

theorem Filled.image (a : Filled A H) (e : Plane ≃ₜ Plane) :
    Filled (e '' A) (e '' H) :=
  ⟨image_mono a.inside,a.compact.image e.continuous,
    a.connected.image _ e.continuous.continuousOn,
    by rw [← e.image_compl];exact a.outside.image _ e.continuous.continuousOn,
    by rw [← e.image_frontier];exact image_mono a.rim⟩

theorem nesting (a : Filled A H) (b : Filled B K) (i : IsConnected A) (d : Disjoint A B)
    (v : (H ∩ K).Nonempty) : H ⊆ K ∨ K ⊆ H := by
  by_cases m : (A ∩ K).Nonempty
  · exact .inl (a.minimal b.compact b.outside
      (avoid_rim b.compact.isClosed i.isPreconnected (d.mono_right b.rim) m))
  exact .inr (avoid_rim a.compact.isClosed b.connected.isPreconnected
    (disjoint_left.mpr fun x e z => m ⟨x,a.rim z,e⟩) (by rwa [inter_comm]))

theorem bounded_shift (k : IsCompact H) (n : H.Nonempty) {e : Plane → Plane}
    {f : Plane → ℝ} (c : Continuous f) {r : ℝ} (j : ∀ x, f (e x) = f x + r)
    (s : H ⊆ e '' H ∨ e '' H ⊆ H) : r = 0 := by
  obtain ⟨x,a,l⟩ := k.exists_isMinOn n c.continuousOn
  obtain ⟨y,b,u⟩ := k.exists_isMaxOn n c.continuousOn
  rcases s with s|s
  · obtain ⟨w,d,g⟩ := s a
    obtain ⟨z,m,h⟩ := s b
    have p : f x ≤ f w := l d
    have q : f z ≤ f y := u m
    rw [← g,j] at p
    rw [← h,j] at q
    linarith
  have p : f x ≤ f (e x) := l (s ⟨x,a,rfl⟩)
  have q : f (e y) ≤ f y := u (s ⟨y,b,rfl⟩)
  rw [j] at p q
  linarith

theorem Filled.inj (a : Filled A H) (c : IsConnected A) (v : InjOn wrap A) : InjOn wrap H := by
  intro x h y k j
  obtain ⟨z,rfl⟩ := wrap_eq.mp j
  let e : Plane ≃ₜ Plane := .addRight ((2*z.q:ℝ),(2*z.p:ℝ))
  have g : (H ∩ e '' H).Nonempty := ⟨_,h,y,k,rfl⟩
  by_cases d : Disjoint A (e '' A)
  · have s := nesting a (a.image e) c d g
    have l := bounded_shift a.compact a.connected.nonempty continuous_fst
      (r := 2*z.q) (fun _ => rfl) s
    have m := bounded_shift a.compact a.connected.nonempty continuous_snd
      (r := 2*z.p) (fun _ => rfl) s
    exact Prod.ext (by show y.1 + 2*z.q = y.1;rw [l,add_zero])
      (by show y.2 + 2*z.p = y.2;rw [m,add_zero])
  obtain ⟨_,i,w,u,rfl⟩ := not_disjoint_iff.mp d
  have t := v i u (wrap_period w z)
  have l : w.1+2*z.q = w.1 := congrArg Prod.fst t
  have m : w.2+2*z.p = w.2 := congrArg Prod.snd t
  exact Prod.ext (by show y.1 + 2*z.q = y.1;linarith)
    (by show y.2 + 2*z.p = y.2;linarith)

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
