import ArborescentTopology.Regions

/-!
# Finite identifications on a parametrized circle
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

def lap (t : I) := phase (2*t.val)

theorem lap_cont : Continuous lap :=
  phase_quotient.continuous.comp (continuous_const.mul continuous_subtype_val)

theorem lap_onto : Function.Surjective lap := by
  intro z
  let x := AddCircle.equivIco (2:ℝ) 0 z
  have b : x.val ∈ Set.Ico (0:ℝ) (0+2) := x.prop
  let t : I := ⟨x.val/2,by constructor <;> linarith [b.1,b.2]⟩
  have e : phase x.val = z := AddCircle.coe_equivIco
  exact ⟨t,(congrArg phase (show 2*(t:ℝ) = x.val from mul_div_cancel₀ _ (by norm_num))).trans e⟩

theorem lap_ends : lap 0 = lap 1 :=
  phase_iff.mpr ⟨-1,by norm_num⟩

theorem lap_factor {g : I → ℝ} (h : g 0 = g 1) {s t : I} (e : lap s = lap t) : g s = g t := by
  obtain ⟨k,d⟩ := phase_iff.mp e
  have a : -1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 1 := by constructor <;> linarith [s.prop.1,s.prop.2,t.prop.1,t.prop.2]
  have b : -1 ≤ k ∧ k ≤ 1 := by exact_mod_cast a
  obtain ⟨_,_⟩ := b
  interval_cases k
  · norm_num at d
    have u : s = 0 := Subtype.ext (show (s:ℝ) = 0 by linarith [s.prop.1,t.prop.2])
    have v : t = 1 := Subtype.ext (show (t:ℝ) = 1 by linarith [s.prop.1,t.prop.2])
    rwa [u,v]
  · norm_num at d
    exact congrArg g (Subtype.ext (by linarith))
  norm_num at d
  have u : s = 1 := Subtype.ext (show (s:ℝ) = 1 by linarith [s.prop.2,t.prop.1])
  have v : t = 0 := Subtype.ext (show (t:ℝ) = 0 by linarith [s.prop.2,t.prop.1])
  rw [u,v,h]

/-- The extra pair identifies the two ends of the interval. -/
theorem circle_marks {X : Type} [TopologicalSpace X] (e : Angle ≃ₜ X)
    {f : X → Boundary} (a : Continuous f) {l r : α → X}
    (b : ∀ i, f (l i) = f (r i)) (d : ∀ x y, f x = f y → x = y ∨
      ∃ i, (x = l i ∧ y = r i) ∨ (x = r i ∧ y = l i)) :
    ∃ T : Ties (Set.range f) (Option α), T.run = f ∘ e ∘ lap ∧ T.l none = 0 ∧ T.r none = 1 ∧
      (∀ i, e (lap (T.l (some i))) = l i) ∧ (∀ i, e (lap (T.r (some i))) = r i) := by
  let u := e ∘ lap
  have c := e.surjective.comp lap_onto
  choose L s using fun i => c (l i)
  choose R t using fun i => c (r i)
  have w : Set.range (f ∘ u) = Set.range f := by rw [Set.range_comp,Set.range_eq_univ.mpr c,Set.image_univ]
  refine ⟨⟨_,a.comp (e.continuous.comp lap_cont),w,fun i => i.elim 0 L,fun i => i.elim 1 R,?_,?_⟩,rfl,rfl,rfl,s,t⟩
  · rintro (_|i)
    · exact congrArg (f ∘ e) lap_ends
    exact (congrArg f (s i)).trans ((b i).trans (congrArg f (t i)).symm)
  intro g h x y m
  have v {x y} (q : u x = u y) : g x = g y := lap_factor (h none) (e.injective q)
  rcases d (u x) (u y) m with k|⟨i,⟨j,k⟩|⟨j,k⟩⟩
  · exact v k
  · exact (v (j.trans (s i).symm)).trans ((h (some i)).trans (v ((t i).trans k.symm)))
  exact (v (j.trans (t i).symm)).trans ((h (some i)).symm.trans (v ((s i).trans k.symm)))

theorem circle_ties {X : Type} [TopologicalSpace X] (e : Angle ≃ₜ X)
    {f : X → Boundary} (a : Continuous f) {l r : α → X}
    (b : ∀ i, f (l i) = f (r i)) (d : ∀ x y, f x = f y → x = y ∨
      ∃ i, (x = l i ∧ y = r i) ∨ (x = r i ∧ y = l i)) :
    Nonempty (Ties (Set.range f) (Option α)) := by
  obtain ⟨T,_⟩ := circle_marks e a b d
  exact ⟨T⟩

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
