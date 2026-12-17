import ArborescentTopology.DrawingSigns

/-!
# Changing the parametrization of an embedded circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

open LocalCrossing

variable {K : Set RoundThree} {k : ℕ} {u : Angle ≃ₜ K} {D : Crossings K k} {i : Fin k}

variable {v : Angle ≃ₜ K} {f : ℝ → ℝ} {a : I → K}

/-- The lift of the change of parameter from u to v. -/
def Change (u v : Angle ≃ₜ K) (f : ℝ → ℝ) :=
  Continuous f ∧ ∀ t, v (phase (f t)) = u (phase t)

theorem change (u v : Angle ≃ₜ K) :
    ∃ f, Change u v f ∧ (StrictMono f ∨ StrictAnti f) := by
  let e := u.trans v.symm
  obtain ⟨f,_,c,p,_⟩ := Graph.unroll_map e.continuous
  obtain ⟨g,_,b,r,_⟩ := Graph.unroll_map e.symm.continuous
  have t (x) : phase (g (f x)) = phase x := by rw [r,p,e.symm_apply_apply]
  obtain ⟨n,d⟩ := phase_iff.mp (t 0)
  have w : g ∘ f = fun x : ℝ => x+2*n := by
    refine circle_cover.eq_of_comp_eq (b.comp c) (continuous_id.add continuous_const)
      (funext fun x => ?_) 0 d
    exact (t x).trans (phase_iff.mpr ⟨n,rfl⟩).symm
  have j : Function.Injective f := by
    intro x y h
    have q := congrArg g h
    change (g ∘ f) x = (g ∘ f) y at q
    rw [w] at q
    exact add_right_cancel q
  exact ⟨f,⟨c,fun x => by rw [p]; exact v.apply_symm_apply _⟩,c.strictMono_of_inj j⟩

theorem Change.forward (h : Change u v f) (p : StrictMono f)
    (l : Ordered u a) : Ordered v a := by
  obtain ⟨g,c,m,w⟩ := l
  exact ⟨_,h.1.comp c,p.comp m,fun t => (h.2 _).trans (w t)⟩

theorem Change.reverse (h : Change u v f) (p : StrictAnti f)
    (l : Ordered u a) : Ordered v (a ∘ σ) := by
  obtain ⟨g,c,m,w⟩ := l
  exact ⟨_,h.1.comp (c.comp symmHomeomorph.continuous),fun _ _ t => p (m (symm_lt_symm.mpr t)),
    fun t => (h.2 _).trans (w _)⟩

theorem Change.reversed_chart (h : Change u v f) (p : StrictAnti f)
    (q : Chart u D i F) : Chart v D i ((axes (fun _ => false)).trans F) := by
  intro b
  obtain ⟨a,l,r,k⟩ := q b
  refine ⟨_,h.reverse p l,?_,fun t => ?_⟩
  · change a (LocalCrossing.orient false Patch.half) = _
    rw [orient_half,r]
  rw [Function.comp_apply,k,Homeomorph.trans_apply]
  congr 1
  cases b <;> simp [axes,LocalCrossing.axis,flip_axis,flip_zero] <;> rfl

theorem sign_change (P : Projection K k) (u v : Angle ≃ₜ K) (D : Crossings K k) :
    signAt u D = signAt v D := by
  obtain ⟨f,h,m⟩ := change u v
  funext i
  obtain ⟨F,c⟩ := chart_exists P u D i
  rcases m with p|p
  · have d : Chart v D i F := by
      intro b
      obtain ⟨a,l,q,w⟩ := c b
      exact ⟨a,h.forward p l,q,w⟩
    rw [d.sign,c.sign]
  rw [c.sign,(h.reversed_chart p c).sign,product,axes_parity]
  simp

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
