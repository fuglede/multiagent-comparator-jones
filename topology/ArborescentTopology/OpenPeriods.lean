import ArborescentTopology.LocalComparison

/-!
# Extending a cocycle across a branch locus on an open region
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]
    {W U : Set X} {x : X} {c : Cochain X G} {f g : X → G}

theorem adjusted_at (p : Access W) {r : X → X → G} (s : Germ W c (r x) x)
    (h : Germ W c f x) (k : Germ W c g x) {a : G} (u : Constant W (f-g) x a) :
    adjusted W r f x - adjusted W r g x = a := by
  by_cases j : x ∈ W
  · rw [adjusted_open j,adjusted_open j];exact u.self_of_nhds j
  have b := constant_difference p h s
  have d := constant_difference p k s
  simp only [adjusted,j,ite_false,dite_eq_left b,dite_eq_left d]
  apply constant_unique p _ u
  filter_upwards [b.choose_spec,d.choose_spec] with y v w t
  rw [← v t,← w t]
  simp

def LocallyClosed (U : Set X) (c : Cochain X G) :=
  ∀ x ∈ U, ∃ f, ∀ᶠ y in 𝓝 x, PotentialAt c f y

theorem LocallyClosed.pullback {Y : Type} [TopologicalSpace Y] (h : LocallyClosed U c)
    {e : Y → X} (k : Continuous e) (j : ∀ y, e y ∈ U) : Closed (pull c e) := by
  intro y
  obtain ⟨f,t⟩ := h _ (j y)
  exact ⟨f ∘ e,(k.continuousAt.eventually t).mono
    fun _ a => a.pullback k.continuousAt rfl⟩

theorem extend_open (p : Access W) (w : IsOpen W) (o : IsOpen U)
    (l : ∀ x ∈ U, ∃ f, Germ W c f x) :
    ∃ b : Cochain X G, LocallyClosed U b ∧ ∀ x ∈ U, x ∈ W → ∀ᶠ y in 𝓝 x, b x y = c x y := by
  classical
  let r (x : X) := if h : x ∈ U then (l x h).choose else 0
  have s (x : X) (h : x ∈ U) : Germ W c (r x) x := by
    rw [show r x = (l x h).choose by simp [r,h]]
    exact (l x h).choose_spec
  let t (x : X) := adjusted W r (r x)
  let b : Cochain X G := fun x y => t x y - t x x
  refine ⟨b,?_,?_⟩
  · intro x a
    refine ⟨t x,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr (s x a),o.mem_nhds a] with y j i
    obtain ⟨g,u⟩ := constant_difference p (s y i) j
    have d := adjusted_at p (s y i) (s y i) j u
    filter_upwards [eventually_eventually_nhds.mpr (s y i),eventually_eventually_nhds.mpr j,
      eventually_eventually_nhds.mpr u,o.mem_nhds i] with z h v f k
    have e := adjusted_at p (s z k) h v f
    exact sub_eq_sub_iff_sub_eq_sub.mp (e.trans d.symm)
  intro x a d
  filter_upwards [(s x a).self_of_nhds d,w.mem_nhds d] with y j m
  simp only [b,t,adjusted_open m,adjusted_open d,j]

end Jones.Arborescent.Pillow.Geometry.Comparison
