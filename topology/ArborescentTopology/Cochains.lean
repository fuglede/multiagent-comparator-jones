import ArborescentTopology.AllCovers

/-!
# Additive cocycles near the diagonal, pullback and primitives
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

/-- Only the germ of c x at x enters the definitions. No continuity
of individual choices of origins in the discrete fibers is required. -/
abbrev Cochain (X G : Type) := X → X → G

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]

def pull (c : Cochain X G) (f : Y → X) : Cochain Y G := fun x y => c (f x) (f y)

def PotentialAt (c : Cochain X G) (f : X → G) (x : X) :=
  ∀ᶠ y in 𝓝 x, c x y = f y - f x

def Potential (c : Cochain X G) (f : X → G) := ∀ x, PotentialAt c f x

def Closed (c : Cochain X G) := ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, PotentialAt c f y

def Exact (c : Cochain X G) := ∃ f, Potential c f

variable {a b c : Cochain X G} {f g : X → G} {x : X}

theorem PotentialAt.sub (p : PotentialAt a f x) (q : PotentialAt b g x) :
    PotentialAt (a-b) (f-g) x := by
  filter_upwards [p,q] with y u v
  simp only [Pi.sub_apply,u,v]
  abel

theorem PotentialAt.add (p : PotentialAt a f x) (q : PotentialAt b g x) :
    PotentialAt (a+b) (f+g) x := by
  filter_upwards [p,q] with y u v
  simp only [Pi.add_apply,u,v]
  abel

theorem PotentialAt.pullback (p : PotentialAt a f x) {u : Y → X} {y : Y}
    (h : ContinuousAt u y) (e : u y = x) : PotentialAt (pull a u) (f ∘ u) y := by
  subst x
  exact h.eventually p

theorem Potential.sub (p : Potential a f) (q : Potential b g) : Potential (a-b) (f-g) :=
  fun x => (p x).sub (q x)

theorem Potential.add (p : Potential a f) (q : Potential b g) : Potential (a+b) (f+g) :=
  fun x => (p x).add (q x)

theorem Potential.translate (p : Potential a f) (k : G) : Potential a (fun x => f x + k) := by
  intro x
  filter_upwards [p x] with y e
  rw [e]
  abel

theorem Potential.pullback (p : Potential a f) {u : Y → X} (h : Continuous u) :
    Potential (pull a u) (f ∘ u) := fun y => (p (u y)).pullback h.continuousAt rfl

theorem Exact.closed (p : Exact a) : Closed a := by
  obtain ⟨f,t⟩ := p
  exact fun _ => ⟨f,Eventually.of_forall t⟩

theorem Exact.pullback (p : Exact a) {u : Y → X} (h : Continuous u) : Exact (pull a u) := by
  obtain ⟨_,t⟩ := p
  exact ⟨_,t.pullback h⟩

theorem Closed.sub (p : Closed a) (q : Closed b) : Closed (a-b) := by
  intro x
  obtain ⟨f,e⟩ := p x
  obtain ⟨g,d⟩ := q x
  exact ⟨_,(e.and d).mono fun _ v => v.1.sub v.2⟩

theorem Closed.add (p : Closed a) (q : Closed b) : Closed (a+b) := by
  intro x
  obtain ⟨f,e⟩ := p x
  obtain ⟨g,d⟩ := q x
  exact ⟨_,(e.and d).mono fun _ v => v.1.add v.2⟩

theorem Closed.pullback (p : Closed a) {u : Y → X} (h : Continuous u) :
    Closed (pull a u) := by
  intro y
  obtain ⟨f,t⟩ := p (u y)
  refine ⟨f ∘ u,?_⟩
  filter_upwards [h.continuousAt.eventually t] with z v
  exact v.pullback h.continuousAt rfl

theorem Closed.diagonal (p : Closed c) (x) : c x x = 0 := by
  obtain ⟨f,t⟩ := p x
  have h : ∀ᶠ y in 𝓝 x, c x y = f y - f x := t.self_of_nhds
  exact h.self_of_nhds.trans (sub_self _)

omit [AddCommGroup G] in
theorem constant_of_local [PreconnectedSpace X] (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x)
    (x y : X) : f x = f y := by
  have t : IsClopen {z | f z = f x} := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro u e
      exact (h u).mono fun v a b => e (a.symm.trans b)
    · apply isOpen_iff_mem_nhds.mpr
      intro u e
      exact (h u).mono fun v a => a.trans e
  have e : y ∈ {z | f z = f x} := by rw [t.eq_univ ⟨x,rfl⟩];exact trivial
  exact Eq.symm e

theorem Potential.unique [PreconnectedSpace X] (p : Potential c f) (q : Potential c g)
    (x y : X) : f y - f x = g y - g x := by
  have e : f x - g x = f y - g y := by
    apply constant_of_local (f := f-g) _ x y
    intro z
    filter_upwards [p z,q z] with t u v
    simp only [Pi.sub_apply]
    exact sub_eq_sub_iff_sub_eq_sub.mp (u.symm.trans v)
  exact sub_eq_sub_iff_sub_eq_sub.mp e.symm

end Jones.Arborescent.Pillow.Geometry.Periods
