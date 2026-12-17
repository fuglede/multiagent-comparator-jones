import ArborescentTopology.BorderDegree

/-!
# Expressing maps to a circle by point windings and continuous lifts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {S T : Set ℝ} {D E : Set Plane}

open Periods
variable {p x : Plane} {r : ℝ} {f : Plane → Angle}

/-- Fill a small disk after subtracting one winding term. The new
circle map is regular at the chosen point and retains the required
identity on the original compact set. -/
theorem remove (d : IsClosed D) (e : IsClosed E) (w : p ∉ D) (v : p ∉ E)
    (b : ContinuousOn f (Insert.insert p E)ᶜ) :
    ∃ (n : ℤ) (g : Plane → Angle), ContinuousOn g Eᶜ ∧
      ∀ x ∈ D, f x = g x + n • arg (x-p) := by
  classical
  obtain ⟨r,a,m⟩ := disk_inside (d.union e) (p := p) (by simp [w,v])
  have t : Continuous (f ∘ orbit p r) := by
    refine b.comp_continuous (orbit_cont _ _) ?_
    rintro z (h|h)
    · have l := orbit_size a p z
      rw [h,size_self] at l
      exact a.ne l
    exact (m _ (.inr h)).ne (orbit_size a p z).symm
  obtain ⟨n,u,c,h⟩ := peel_border a t
  let U := {x | size p x < r}
  let l (x) := f x - n • arg (x-p)
  let g := U.piecewise (phase ∘ u) l
  have o : IsOpen U := isOpen_lt (size_cont _) continuous_const
  have j : ContinuousOn g Eᶜ := by
    refine ContinuousOn.piecewise (fun x k =>
      h _ (frontier_lt_subset_eq (size_cont _) continuous_const k.2))
      (phase_quotient.continuous.comp c).continuousOn ?_
    rw [o.isClosed_compl.closure_eq]
    have z (x) (k : x ∈ Eᶜ ∩ Uᶜ) : x ≠ p := by
      rintro rfl
      exact k.2 (show size _ _ < r by rwa [size_self])
    have q : ContinuousOn (fun x => arg (x-p)) (Eᶜ ∩ Uᶜ) := fun x k =>
      ((arg_cont (sub_ne_zero.mpr (z x k))).comp (f := fun x => x-p)
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    exact (b.mono (fun x k t => t.elim (z x k) k.1)).sub (q.zsmul n)
  refine ⟨n,g,j,?_⟩
  intro x b
  have s : x ∉ U := (m _ (.inl b)).not_gt
  rw [show g x = l x from Set.piecewise_eq_of_notMem _ _ _ s]
  exact (sub_add_cancel _ _).symm

/-- An induction principle for angular data on any compact plane set.
Real lifts and winding around a single omitted point suffice. -/
theorem by_poles (d : IsCompact D) (a : ContinuousOn f D)
    (Z : (Plane → Angle) → Prop)
    (start : ∀ u : Plane → ℝ, Continuous u → Z (phase ∘ u))
    (congr : ∀ g h, Set.EqOn g h D → Z g → Z h)
    (add : ∀ g (x : Plane) (n : ℤ), ContinuousOn g D → x ∉ D →
      Z g → Z (fun y => g y + n • arg (y-x))) : Z f := by
  classical
  obtain ⟨E,h,b,e,c,k⟩ := finite_poles d a
  refine congr h _ k ?_
  clear k a
  induction E, b using Set.Finite.induction_on generalizing h with
  | empty =>
    rw [Set.compl_empty,continuousOn_univ] at c
    obtain ⟨u,v,w⟩ := plane_log c
    exact congr _ _ (fun x _ => w x) (start _ v)
  | @insert p E v m ih =>
    rw [Set.disjoint_insert_right] at e
    obtain ⟨n,g,l,q⟩ := remove d.isClosed m.isClosed e.1 v c
    exact congr _ _ (fun x r => (q x r).symm)
      (add g p n (l.mono (Set.disjoint_left.mp e.2)) e.1 (ih g e.2 l))

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
