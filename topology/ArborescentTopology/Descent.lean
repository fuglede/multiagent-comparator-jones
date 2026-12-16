import ArborescentTopology.ZeroPeriods

/-!
# Potentials on a closed union and exactness of restrictions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A property holding locally above every point of a fiber holds
throughout all fibers in some neighborhood of the value. -/
theorem nearby {f : X → Y} (a : IsClosedMap f) {p : Y} {R : X → Prop}
    (h : ∀ x, f x = p → ∀ᶠ u in 𝓝 x, R u) :
    ∀ᶠ y in 𝓝 p, ∀ x, f x = y → R x := by
  let U := interior {x | R x}
  have e : p ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨x,b,rfl⟩
    exact b (mem_interior_iff_mem_nhds.mpr (h x rfl))
  filter_upwards [(a _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds e] with y u
  intro x r
  have t : x ∈ U := by by_contra v;exact u ⟨x,v,r⟩
  exact interior_subset t

variable [AddCommGroup G] {a b : Cochain X G} {f g : X → G} {x : X}

def Agree (a b : Cochain X G) := ∀ x, ∀ᶠ y in 𝓝 x, a x y = b x y

omit [AddCommGroup G] in
theorem Agree.symm (e : Agree a b) : Agree b a :=
  fun x => (e x).mono fun _ t => t.symm

theorem Agree.exact (e : Agree a b) : Exact (a-b) :=
  ⟨fun _ => 0,fun x => (e x).mono fun _ t => by simp [t]⟩

theorem PotentialAt.congr (p : PotentialAt a f x) (t : ∀ᶠ y in 𝓝 x, f y = g y) :
    PotentialAt a g x := by
  filter_upwards [p,t] with y u v
  rw [← v,← t.self_of_nhds,u]

theorem PotentialAt.translate (p : PotentialAt a f x) (k : G) :
    PotentialAt a (fun x => f x + k) x := by
  filter_upwards [p] with y e
  rw [add_sub_add_right_eq_sub,e]

theorem PotentialAt.of_agree (p : PotentialAt a f x) (e : Agree a b) :
    PotentialAt b f x := (p.and (e x)).mono fun _ v => v.2.symm.trans v.1

section Sewn

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
variable (P : Ports Z X Y)

theorem sewn_nhds {p : P.Space} {R : P.Space → Prop}
    (l : ∀ x, P.left x = p → ∀ᶠ u in 𝓝 x, R (P.left u))
    (r : ∀ y, P.right y = p → ∀ᶠ v in 𝓝 y, R (P.right v)) : ∀ᶠ q in 𝓝 p, R q := by
  filter_upwards [nearby P.left_continuous.isClosedMap l,
    nearby P.right_continuous.isClosedMap r] with q a b
  rcases P.sides q with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact a x rfl
  · exact b y rfl

variable {c : Cochain P.Space G} {F : P.Space → G} {p : P.Space}

theorem sewn_local
    (l : ∀ x, P.left x = p → PotentialAt (pull c P.left) (F ∘ P.left) x)
    (r : ∀ y, P.right y = p → PotentialAt (pull c P.right) (F ∘ P.right) y) :
    PotentialAt c F p := by
  apply sewn_nhds P
  · rintro x rfl
    exact l x rfl
  rintro y rfl
  exact r y rfl

theorem sewn_potential (l : Potential (pull c P.left) (F ∘ P.left))
    (r : Potential (pull c P.right) (F ∘ P.right)) : Potential c F :=
  fun _ => sewn_local P (fun x _ => l x) (fun y _ => r y)

theorem exact_sewn [ConnectedSpace Z] :
    Exact c ↔ Exact (pull c P.left) ∧ Exact (pull c P.right) := by
  refine ⟨fun h => ⟨h.pullback P.left_continuous,h.pullback P.right_continuous⟩,?_⟩
  rintro ⟨⟨f,u⟩,⟨g,v⟩⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have e : pull (pull c P.left) P.l = pull (pull c P.right) P.r := by
    funext a b; simp only [pull,P.seam]
  have h := u.pullback P.a.continuous
  rw [e] at h
  let k := f (P.l z) - g (P.r z)
  have t (w : Z) : f (P.l w) = g (P.r w) + k := by
    have d := h.unique (v.pullback P.b.continuous) z w
    simp only [Function.comp_apply] at d
    rw [← sub_eq_iff_eq_add',sub_eq_sub_iff_sub_eq_sub]
    exact d
  exact ⟨P.combine (f := f) (g := fun y => g y + k) t,sewn_potential P u (v.translate k)⟩

end Sewn

end Jones.Arborescent.Pillow.Geometry.Periods
