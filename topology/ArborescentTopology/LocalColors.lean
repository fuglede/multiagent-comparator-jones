import ArborescentTopology.Colors

/-!
# Local compatibility and the unique point with a prescribed label
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {τ : X → X} {r : X → Y} {K : Set Y}
variable (C : Colors r τ K)

theorem complement_open [CompactSpace X] [T2Space X] [T2Space Y] (h : BranchMap r τ K) :
    IsOpen Kᶜ := by
  have t : K = r '' {x | τ x = x} := by
    ext y
    obtain ⟨x,rfl⟩ := h.quotient.surjective y
    constructor
    · exact fun a => ⟨x,(h.fixed x).mp a,rfl⟩
    rintro ⟨z,k,e⟩
    rw [← e]
    exact (h.fixed _).mpr k
  rw [t]
  exact ((isClosed_eq h.continuous continuous_id).isCompact.image h.quotient.continuous).isClosed.isOpen_compl

namespace Colors

theorem separate {x z : X} (h : r x = r z) (j : C.label x = C.label z) : x = z := by
  rcases (C.branch.orbit _ _).mp h with d|rfl
  · exact d
  by_cases e : r z ∈ K
  · exact (C.branch.fixed _).mp e
  rw [C.change _ e] at j
  exact one_ne_zero (show (1:Bit) = 0 from add_left_cancel (j.trans (add_zero _).symm)) |>.elim

theorem point (y : Y) (a : Bit) : ∃ x, r x = y ∧ (y ∉ K → C.label x = a) := by
  obtain ⟨x,rfl⟩ := C.branch.quotient.surjective y
  rcases bit_cases (a-C.label x) with t|t
  · exact ⟨x,rfl,fun _ => (sub_eq_zero.mp t).symm⟩
  exact ⟨τ x,C.branch.over _,fun d => (C.change _ d).trans (sub_eq_iff_eq_add'.mp t).symm⟩

variable [CompactSpace X] [T2Space X] [T2Space Y]

theorem local_potential {y : Y} (j : y ∉ K) :
    ∃ F, ∀ᶠ u in 𝓝 y, PotentialAt C.c F u := by
  obtain ⟨x,rfl⟩ := C.branch.quotient.surjective y
  obtain ⟨e,m,l⟩ := C.branch.local_chart x j
  have a : r x ∈ e.target := by rw [l];exact e.map_source m
  have w (u) (k : u ∈ e.target) : r (e.symm u) = u := by rw [l,e.right_inv k]
  refine ⟨C.label ∘ e.symm,?_⟩
  have o := complement_open C.branch
  filter_upwards [e.open_target.mem_nhds a,o.mem_nhds j] with u k d
  have t := (e.symm.continuousAt k).eventually (C.records (e.symm u) (by rwa [w u k]))
  filter_upwards [t,e.open_target.mem_nhds k] with v b n
  simpa only [Function.comp_apply,pull,w _ k,w _ n] using b

theorem closed {f : S → Y} (t : Continuous f) (j : ∀ s, f s ∉ K) : Closed (pull C.c f) := by
  intro s
  obtain ⟨F,u⟩ := C.local_potential (j s)
  refine ⟨F ∘ f,?_⟩
  filter_upwards [t.continuousAt.eventually u] with z d
  exact d.pullback t.continuousAt rfl

omit [T2Space X] in
theorem continuous {f : S → X} (t : Continuous (r ∘ f))
    (j : ∀ x, r (f x) ∉ K → PotentialAt (pull C.c (r ∘ f)) (C.label ∘ f) x) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x U a
  change ∀ᶠ y in 𝓝 x, f y ∈ U
  by_cases k : r (f x) ∈ K
  · have m : ∀ y, r y = r (f x) → ∀ᶠ z in 𝓝 y, z ∈ U := by
      intro y d
      have e := (C.branch.orbit _ _).mp d
      rw [(C.branch.fixed _).mp k,or_self] at e
      rwa [e]
    have b := nearby C.branch.quotient.continuous.isClosedMap m
    filter_upwards [t.continuousAt.eventually b] with y u
    exact u _ rfl
  let V := {z | C.c (r (f x)) (r z) = C.label z - C.label (f x)}
  have w : r '' (U ∩ V) ∈ 𝓝 (r (f x)) :=
    C.branch.openMap.image_mem_nhds (inter_mem a (C.records _ k))
  filter_upwards [t.continuousAt.eventually w,j x k] with y d e
  obtain ⟨z,⟨b,i⟩,s⟩ := d
  change C.c (r (f x)) (r z) = _ at i
  rw [s] at i
  have l : C.label (f y) = C.label z := sub_left_inj.mp (e.symm.trans i)
  exact (C.separate s l.symm) ▸ b

end Colors

end Jones.Arborescent.Pillow.Geometry.Comparison
