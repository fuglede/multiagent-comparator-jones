import ArborescentTopology.LocalColors

/-!
# Matching the two sheets by a potential on the complement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {τ : X → X} {ρ : Y → Y} {r : X → S} {s : Y → S} {K : Set S}
variable (C : Colors r τ K) (D : Colors s ρ K)

theorem Colors.select_label (x y : X) (h : r x = r y)
    (j : r y ∉ K → C.label x = C.label y) : x = y := by
  by_cases k : r y ∈ K
  · have e := (C.branch.orbit _ _).mp h
    rwa [(C.branch.fixed _).mp k,or_self] at e
  exact C.separate h (j k)

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space S]

theorem Colors.equivalent {f : S → Bit}
    (j : ∀ x ∈ Kᶜ, PotentialAt (C.c - D.c) f x) :
    ∃ e : X ≃ₜ Y, s ∘ e = r ∧ ∀ x, e (τ x) = ρ (e x) := by
  choose e m n using fun x => D.point (r x) (C.label x - f (r x))
  have g : s ∘ e = r := funext m
  have a : Function.Injective e := by
    intro x y h
    have l := (m x).symm.trans ((congrArg s h).trans (m y))
    apply C.select_label x y l
    intro k
    have t := n x (by rwa [l])
    rw [h,n y k,l] at t
    exact (sub_left_inj.mp t).symm
  have b : Function.Surjective e := by
    intro y
    obtain ⟨x,l,d⟩ := C.point (s y) (D.label y + f (s y))
    refine ⟨x,D.select_label _ _ ((m x).trans l) ?_⟩
    intro k
    rw [n x (by rwa [l]),l,d k,add_sub_cancel_right]
  have t : Continuous e := by
    apply D.continuous (g.symm ▸ C.branch.quotient.continuous)
    intro x k
    rw [m] at k
    rw [g]
    have u := (C.records x k).sub ((j _ k).pullback C.branch.quotient.continuous.continuousAt rfl)
    rw [show pull C.c r - pull (C.c - D.c) r = pull D.c r from
      funext fun _ => funext fun _ => sub_sub_cancel _ _] at u
    apply u.congr
    filter_upwards [C.branch.quotient.continuous.continuousAt.eventually
      ((complement_open C.branch).mem_nhds k)] with y h
    exact (n y h).symm
  let E := Equiv.ofBijective e ⟨a,b⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := E) t,g,?_⟩
  intro x
  change e (τ x) = ρ (e x)
  apply D.select_label
  · rw [m,C.branch.over,D.branch.over,m]
  intro k
  rw [D.branch.over,m] at k
  rw [n _ (by rwa [C.branch.over]),C.branch.over,C.change _ k,
    D.change _ (by rwa [m]),n _ k,add_sub_right_comm]

end Jones.Arborescent.Pillow.Geometry.Comparison
