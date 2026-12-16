import ArborescentTopology.CyclicChoice

/-!
# Components and deck action when the period is multiplied by an integer
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X : Type} [TopologicalSpace X] {c : Cochain X ℤ}

def scaled (n : ℤ) (c : Cochain X ℤ) := change (zmultiplesHom ℤ n) c

theorem scaled_closed (h : Closed c) (n : ℤ) : Closed (scaled n c) := h.map _

theorem scaled_integral (h : Closed c) (n : ℤ) {x y : X} (p : Route x y) :
    integral (scaled_closed h n) p = n * integral h p := by
  exact (integral_map h (zmultiplesHom ℤ n) p).trans (by simp [mul_comm])

def residue {n : ℤ} (p : Sheet (scaled n c)) : ZMod n.natAbs := p.label

variable {n : ℤ}

omit [TopologicalSpace X] in
theorem residue_move (p : Sheet (scaled n c)) (k : ℤ) :
    residue (move k p) = residue p + k := by simp [residue,move]

omit [TopologicalSpace X] in
theorem residue_iff (p q : Sheet (scaled n c)) :
    residue p = residue q ↔ n ∣ q.label - p.label := by
  rw [eq_comm,← sub_eq_zero,residue,residue,← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd]

theorem residue_local (h : Closed c) (p : Sheet (scaled n c)) :
    ∀ᶠ q in 𝓝 p, residue q = residue p := by
  have t := Sheet.potential (scaled_closed h n) (continuous_id (X := Sheet (scaled n c)))
  filter_upwards [t p] with q u
  rw [eq_comm,residue_iff]
  change ((zmultiplesHom ℤ n) (c p.base q.base)) = q.label - p.label at u
  rw [← u]
  simp

omit [TopologicalSpace X] in
theorem residue_onto [Nonempty X] (n : ℤ) :
    Function.Surjective (residue (n := n) (c := c)) := by
  intro i
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective i
  exact ⟨⟨x,m⟩,rfl⟩

theorem on_path {Y : Type} {f : X → Y} (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x)
    {x y} (p : Joined x y) : f x = f y := by
  obtain ⟨γ⟩ := p
  have e : ∀ t, ∀ᶠ u in 𝓝 t, (f ∘ γ) u = (f ∘ γ) t :=
    fun t => γ.continuous.continuousAt.eventually (h (γ t))
  simpa using constant_of_local e 0 1

variable [PathConnectedSpace X]

theorem all_periods (h : Closed c) (a : Generator h) (x y : X) (m : ℤ) :
    ∃ γ : Route x y, integral h γ = m := by
  let γ : Route x y := .mk (PathConnectedSpace.somePath x y)
  obtain ⟨b,e⟩ := (a x).2 (m-integral h γ)
  obtain ⟨p,rfl⟩ := class_onto x b
  rw [evaluate_class] at e
  exact ⟨p.toPath.trans γ,by rw [integral_trans,e,sub_add_cancel]⟩

theorem components (h : Closed c) (a : Generator h) (p q : Sheet (scaled n c)) :
    Joined p q ↔ residue p = residue q := by
  refine ⟨on_path (residue_local h),fun e => ?_⟩
  obtain ⟨m,t⟩ := (residue_iff p q).mp e
  obtain ⟨γ,u⟩ := all_periods h a p.base q.base m
  exact (joined_iff (scaled_closed h n) _ _).mpr ⟨γ,by rw [scaled_integral h n,u,t]⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
