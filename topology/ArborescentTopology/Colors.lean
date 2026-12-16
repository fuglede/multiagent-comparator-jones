import ArborescentTopology.DensePeriods

/-!
# The mod-two transition cocycle of a double cover off its branch set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

abbrev Bit := ZMod 2

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  have t := a.val_lt
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with e|e
  · exact .inl ((ZMod.val_eq_zero _).mp e)
  exact .inr ((ZMod.val_injective 2) (e.trans (by decide)))

theorem bit_twice : (1:Bit) + 1 = 0 := by decide

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {τ : X → X} {r : X → Y} {K : Set Y}

structure Colors (r : X → Y) (τ : X → X) (K : Set Y) where
  branch : BranchMap r τ K
  label : X → Bit
  change : ∀ x, r x ∉ K → label (τ x) = label x + 1
  c : Cochain Y Bit
  records : ∀ x, r x ∉ K → PotentialAt (pull c r) label x

theorem labeling (h : BranchMap r τ K) :
    ∃ a : X → Bit, ∀ x, r x ∉ K → a (τ x) = a x + 1 := by
  classical
  let f := Function.surjInv h.quotient.surjective
  let a (x) : Bit := if f (r x) = x then 0 else 1
  refine ⟨a,?_⟩
  intro x t
  have u : τ x ≠ x := fun k => t ((h.fixed x).mpr k)
  have e : r (f (r x)) = r x := Function.rightInverse_surjInv h.quotient.surjective _
  rcases (h.orbit _ _).mp e with j|j
  · simp [a,h.over,j,Ne.symm u]
  simp [a,h.over,j,u,bit_twice]

theorem record_row [T2Space X] (h : BranchMap r τ K) {a : X → Bit}
    (j : ∀ x, r x ∉ K → a (τ x) = a x + 1) (u : Y) :
    ∃ b : Y → Bit, ∀ x, r x = u → u ∉ K → ∀ᶠ y in 𝓝 x, b (r y) = a y - a x := by
  by_cases k : u ∈ K
  · exact ⟨fun _ => 0,fun _ _ d => (d k).elim⟩
  obtain ⟨x,rfl⟩ := h.quotient.surjective u
  obtain ⟨e,m,l⟩ := h.local_chart x k
  let b (z) := a (e.symm z) - a x
  have d : ∀ᶠ y in 𝓝 x, b (r y) = a y - a x := by
    filter_upwards [e.open_source.mem_nhds m] with y t
    unfold b
    rw [show r y = e y from congrFun l _,e.left_inv t]
  refine ⟨b,fun y g _ => ?_⟩
  rcases (h.orbit _ _).mp g with rfl|rfl
  · exact d
  have v : ∀ᶠ z in 𝓝 (τ x), b (r (τ z)) = a (τ z) - a x :=
    h.continuous.continuousAt.eventually (by rwa [h.invol x])
  have n : ∀ᶠ z in 𝓝 (τ x), τ z ≠ z :=
    (isClosed_eq h.continuous continuous_id).isOpen_compl.mem_nhds
      (show τ (τ x) ≠ τ x from fun i => k (by rw [← h.over x];exact (h.fixed _).mpr i))
  filter_upwards [v,n] with z t f
  rw [h.over,j z (fun a => f ((h.fixed _).mp a))] at t
  rw [t,j x k]
  have m : (1:Bit) = -1 := by decide
  rw [sub_add_eq_sub_sub,sub_eq_add_neg (a z + 1),add_right_comm,← sub_eq_add_neg,
    sub_eq_add_neg _ 1,← m]

def colors [T2Space X] (h : BranchMap r τ K) : Colors r τ K where
  branch := h
  label := (labeling h).choose
  change := (labeling h).choose_spec
  c u := (record_row h (labeling h).choose_spec u).choose
  records x e := (record_row h (labeling h).choose_spec (r x)).choose_spec x rfl e

end Jones.Arborescent.Pillow.Geometry.Comparison
