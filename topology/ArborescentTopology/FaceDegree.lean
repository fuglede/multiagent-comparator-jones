import ArborescentTopology.ProjectiveBase

/-!
# Continuous degrees and extension of circle coordinates over a single face
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

theorem unroll_map {f : Angle → Angle} (a : Continuous f) :
    ∃ (F : ℝ → ℝ) (n : ℤ), Continuous F ∧ (∀ t, phase (F t) = f (phase t)) ∧
      ∀ t, F (t+2) = F t + 2*n := by
  let H : C(I × ℝ,Angle) :=
    ⟨fun z => f (phase ((z.1:ℝ)*z.2)),a.comp (phase_quotient.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))⟩
  obtain ⟨u,h⟩ := phase_quotient.surjective (f (phase 0))
  have b (x : ℝ) : H (0,x) = phase ((ContinuousMap.const ℝ u) x) := by
    simp [H,h]
  let L := circle_cover.liftHomotopy H _ b
  let F (t : ℝ) := L (1,t)
  have c : Continuous F := L.continuous.comp (continuous_const.prodMk continuous_id)
  have p (t : ℝ) : phase (F t) = f (phase t) := by
    have e : phase (F t) = H (1,t) := congrFun (circle_cover.liftHomotopy_lifts H _ b) (1,t)
    rw [e];simp [H]
  have k (t : ℝ) : phase (F (t+2)) = phase (F t) := by
    rw [p,p,phase_iff.mpr (show ∃ n : ℤ, t+2 = t+2*n from ⟨1,by simp⟩)]
  obtain ⟨n,d⟩ := phase_iff.mp (k 0)
  have q : (fun t => F (t+2)) = fun t => F t + 2*n := by
    refine circle_cover.eq_of_comp_eq (c.comp (continuous_id.add continuous_const))
      (c.add continuous_const) (funext fun t => ?_) 0 d
    exact (k t).trans (phase_iff.mpr ⟨n,rfl⟩).symm
  exact ⟨F,n,c,p,congrFun q⟩

theorem factor {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {f : X → Z} (a : IsQuotientMap p) (b : Continuous f)
    (h : ∀ x y, p x = p y → f x = f y) :
    ∃ g : Y → Z, Continuous g ∧ ∀ x, g (p x) = f x := by
  let g := f ∘ Function.surjInv a.surjective
  have t (x) : g (p x) = f x := h _ _ (Function.rightInverse_surjInv a.surjective _)
  exact ⟨g,a.continuous_iff.mpr (by rw [show g ∘ p = f from funext t];exact b),t⟩

theorem fill_disk {f : Angle → Angle} {u : ℝ → ℝ} (c : Continuous u)
    (p : ∀ t, phase (u t) = f (phase t)) (k : ∀ t, u (t+2) = u t) :
    ∃ g : Diamond → Angle, Continuous g ∧ ∀ t, g (rim t) = f t := by
  have a (x y) (e : phase x = phase y) : u x = u y := by
    obtain ⟨m,rfl⟩ := phase_iff.mp e
    have b := integer_period (fun n => u (y+2*n)) 0 (fun i => by
      rw [show y+2*((i+1:ℤ):ℝ) = y+2*i+2 by push_cast;ring,k,add_zero]) m
    simpa using b
  obtain ⟨v,h,d⟩ := factor phase_quotient.isQuotientMap c a
  obtain ⟨w,j⟩ := ContinuousMap.exists_extension (rim_continuous.isClosedEmbedding rim_injective)
    (⟨v,h⟩ : C(Angle,ℝ))
  refine ⟨phase ∘ w,phase_quotient.continuous.comp w.continuous,?_⟩
  intro t
  have l : w (rim t) = v t := DFunLike.congr_fun j t
  rw [Function.comp_apply,l]
  obtain ⟨s,rfl⟩ := phase_quotient.surjective t
  rw [d,p]

theorem loop_degree {X : Type} [TopologicalSpace X] (h : Vanishing X)
    {f : X → Angle} {w : Angle → X} (a : Continuous f) (b : Continuous w)
    (k : ℤ) (e : ∀ t : ℝ, f (w (phase t)) = phase (k*t)) : k = 0 := by
  obtain ⟨u,j⟩ := h ((turn_closed (1 : ℤ)).pullback a)
  let v (t : ℝ) := (k:ℝ) * t
  have m : Potential (pull (turnCount (1:ℤ)) (f ∘ w ∘ phase)) (winding 1 ∘ v) := by
    rw [show f ∘ w ∘ phase = phase ∘ v from funext e]
    exact (winding_potential (1:ℤ)).pullback (continuous_const.mul continuous_id)
  have z := m.unique ((j.pullback b).pullback phase_quotient.continuous) 0 2
  have p : phase 2 = phase 0 := phase_iff.mpr ⟨1,by norm_num⟩
  simpa [p,v,winding] using z

end Jones.Arborescent.Pillow.Geometry.Graph
