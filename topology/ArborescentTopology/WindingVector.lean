import ArborescentTopology.RemovePole

/-!
# The vector of integral differences for any angular function on the projected curve
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

variable (T : Ties A α) {f g : Boundary → Angle}

def Ties.index (f : Boundary → Angle) : α → ℤ := by
  classical
  exact if h : ContinuousOn f A then (T.read h).choose_spec.choose else 0

theorem Ties.witness (a : ContinuousOn f A) :
    ∃ u : I → ℝ, Continuous u ∧ (∀ t, phase (u t) = f (T.run t)) ∧
      ∀ i, u (T.l i) = u (T.r i) + 2 * T.index f i := by
  unfold Ties.index
  rw [dite_eq_left a]
  exact ⟨_,(T.read a).choose_spec.choose_spec⟩

theorem Ties.measure (a : ContinuousOn f A)
    {u : I → ℝ} (b : Continuous u) (v : ∀ t, phase (u t) = f (T.run t)) (i) :
    u (T.l i) = u (T.r i) + 2 * T.index f i := by
  obtain ⟨w,c,d,e⟩ := T.witness a
  obtain ⟨k,s⟩ := phase_iff.mp ((v 0).trans (d 0).symm)
  have z : u = fun t => w t + 2*k := by
    refine circle_cover.eq_of_comp_eq b (c.add continuous_const) (funext fun t => ?_) 0 s
    exact ((v t).trans (d t).symm).trans (phase_iff.mpr ⟨k,rfl⟩).symm
  simp only [z,e]
  ring

theorem Ties.computation (a : ContinuousOn f A)
    {u : I → ℝ} (b : Continuous u) (v : ∀ t, phase (u t) = f (T.run t))
    {m : α → ℤ} (k : ∀ i, u (T.l i) = u (T.r i) + 2 * m i) : T.index f = m := by
  funext i
  have t : (T.index f i : ℝ) = (m i : ℝ) := by linarith [T.measure a b v i,k i]
  exact_mod_cast t

theorem Ties.congr (a : ContinuousOn f A) (e : Set.EqOn f g A) :
    T.index f = T.index g := by
  obtain ⟨u,b,v,m⟩ := T.witness a
  exact (T.computation (a.congr e.symm) b (fun t => (v t).trans (e (T.inside t))) m).symm

theorem Ties.lifted {u : Boundary → ℝ} (a : ContinuousOn u A) :
    T.index (phase ∘ u) = 0 := by
  exact T.computation (phase_quotient.continuous.comp_continuousOn a)
    (a.comp_continuous T.cont T.inside) (fun t => rfl) (fun i => by simp [T.cross])

theorem Ties.add (a : ContinuousOn f A) (b : ContinuousOn g A) :
    T.index (f+g) = T.index f + T.index g := by
  obtain ⟨u,c,p,h⟩ := T.witness a
  obtain ⟨v,d,w,k⟩ := T.witness b
  refine T.computation (a.add b) (c.add d) (fun t => ?_) ?_
  · exact (map_add phaseMap _ _).trans (congrArg₂ (· + ·) (p t) (w t))
  intro i
  simp only [Pi.add_apply,h,k,Int.cast_add]
  ring

theorem Ties.smul (a : ContinuousOn f A) (n : ℤ) :
    T.index (n • f) = n • T.index f := by
  obtain ⟨u,c,p,h⟩ := T.witness a
  refine T.computation (a.zsmul _) (c.zsmul n) (fun t => ?_) ?_
  · exact (map_zsmul phaseMap _ _).trans (congrArg (n • ·) (p t))
  intro i
  simp only [Pi.smul_apply,h,zsmul_eq_mul,Int.cast_id,Int.cast_mul]
  ring

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
