import ArborescentTopology.SphereExact

/-!
# Comparing local potentials across a missing branch locus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]
variable {W : Set X} {x : X} {c : Cochain X G} {f g : X → G}

/-- Arbitrarily small neighborhoods with connected, nonempty
intersection with the complement of the branch locus. -/
def Access (W : Set X) :=
  ∀ x ∉ W, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V ∩ W)

def Germ (W : Set X) (c : Cochain X G) (f : X → G) (x : X) :=
  ∀ᶠ y in 𝓝 x, y ∈ W → PotentialAt c f y

def Constant (W : Set X) (f : X → G) (x : X) (a : G) :=
  ∀ᶠ y in 𝓝 x, y ∈ W → f y = a

theorem Access.dense (p : Access W) (x : X) {U : Set X} (t : U ∈ 𝓝 x) :
    (U ∩ W).Nonempty := by
  by_cases a : x ∈ W
  · exact ⟨x,mem_of_mem_nhds t,a⟩
  obtain ⟨_,_,u,k⟩ := p _ a _ t
  exact k.1.mono (Set.inter_subset_inter u (Set.Subset.refl _))

omit [AddCommGroup G] in
theorem constant_unique {a b : G} (p : Access W) (h : Constant W f x a)
    (k : Constant W f x b) : a = b := by
  obtain ⟨y,⟨j,l⟩,d⟩ := p.dense x (h.and k)
  exact (j d).symm.trans (l d)

theorem constant_difference (p : Access W) (h : Germ W c f x) (k : Germ W c g x) :
    ∃ a : G, Constant W (f-g) x a := by
  have t : ∀ᶠ y in 𝓝 x, y ∈ W → ∀ᶠ z in 𝓝 y, (f-g) z = (f-g) y := by
    filter_upwards [h,k] with y u v j
    filter_upwards [u j,v j] with z d e
    exact sub_eq_sub_iff_sub_eq_sub.mp (d.symm.trans e)
  by_cases a : x ∈ W
  · exact ⟨_,(t.self_of_nhds a).mono fun _ e _ => e⟩
  obtain ⟨V,u,b,m⟩ := p _ a _ t
  have : ConnectedSpace (V ∩ W : Set X) := isConnected_iff_connectedSpace.mp m
  have r (y : (V ∩ W : Set X)) :
      ∀ᶠ z in 𝓝 y, (f-g) z.val = (f-g) y.val :=
    continuous_subtype_val.continuousAt.eventually (b y.prop.1 y.prop.2)
  obtain ⟨y⟩ := (inferInstance : Nonempty (V ∩ W : Set X))
  exact ⟨(f-g) y.val,show ∀ᶠ z in 𝓝 x, z ∈ W → (f-g) z = (f-g) y.val from
    (show ∀ᶠ z in 𝓝 x, z ∈ V from u).mono fun z j l =>
      constant_of_local (f := fun z => (f-g) z.val) r ⟨z,j,l⟩ y⟩

/-- Normalize all local origins at a missing point using the same
reference potential. Only locally constant differences are extended. -/
def adjusted (W : Set X) (r : X → X → G) (f : X → G) (x : X) : G := by
  classical
  exact if x ∈ W then f x else
    if h : ∃ a, Constant W (f-r x) x a then h.choose else 0

theorem adjusted_open {r : X → X → G} (j : x ∈ W) :
    adjusted W r f x = f x := by simp [adjusted,j]

theorem adjusted_difference (p : Access W) {r : X → X → G} (s : ∀ z, Germ W c (r z) z)
    (h : Germ W c f x) (k : Germ W c g x) {a : G} (u : Constant W (f-g) x a) :
    adjusted W r f x - adjusted W r g x = a := by
  by_cases j : x ∈ W
  · rw [adjusted_open j,adjusted_open j];exact u.self_of_nhds j
  have b := constant_difference p h (s x)
  have d := constant_difference p k (s x)
  simp only [adjusted,j,ite_false,dite_eq_left b,dite_eq_left d]
  apply constant_unique p _ u
  filter_upwards [b.choose_spec,d.choose_spec] with y v w t
  rw [← v t,← w t]
  simp


theorem adjusted_agree (p : Access W) {r : X → X → G} (s : ∀ z, Germ W c (r z) z)
    (h : Germ W c f x) (k : Germ W c g x) :
    ∀ᶠ y in 𝓝 x, adjusted W r f y - adjusted W r g y =
      adjusted W r f x - adjusted W r g x := by
  obtain ⟨a,u⟩ := constant_difference p h k
  rw [adjusted_difference p s h k u]
  filter_upwards [eventually_eventually_nhds.mpr h,eventually_eventually_nhds.mpr k,
    eventually_eventually_nhds.mpr u] with y t v d
  exact adjusted_difference p s t v d

theorem extend_closed (p : Access W) (w : IsOpen W) (l : ∀ x, ∃ f, Germ W c f x) :
    ∃ b : Cochain X G, Closed b ∧ ∀ x ∈ W, ∀ᶠ y in 𝓝 x, b x y = c x y := by
  choose r s using l
  let t (x : X) := adjusted W r (r x)
  let b : Cochain X G := fun x y => t x y - t x x
  refine ⟨b,?_,?_⟩
  · intro x
    refine ⟨t x,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr (s x)] with y j
    filter_upwards [adjusted_agree p s (s y) j] with z d
    exact sub_eq_sub_iff_sub_eq_sub.mp d
  intro x a
  filter_upwards [(s x).self_of_nhds a,w.mem_nhds a] with y j d
  simp only [b,t,adjusted_open a,adjusted_open d,j]

theorem round_potential {U : Set Three.RoundThree} {a : Cochain Three.RoundThree G}
    (p : Access U) (t : IsOpen U) (j : ∀ x, ∃ f, Germ U a f x) :
    ∃ f, ∀ x ∈ U, PotentialAt a f x := by
  obtain ⟨b,h,e⟩ := extend_closed p t j
  obtain ⟨f,k⟩ := round_exact h
  refine ⟨f,fun x u => ?_⟩
  filter_upwards [e x u,k x] with y l d
  exact l.symm.trans d

end Jones.Arborescent.Pillow.Geometry.Comparison
