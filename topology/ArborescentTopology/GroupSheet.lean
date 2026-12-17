import ArborescentTopology.AllCharacters

/-!
# Local parallel transport with a possibly noncommutative structure group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree Small short_paths)

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {c : Cochain X G} {f g : X → G} {x : X}

def PrimitiveAt (c : Cochain X G) (f : X → G) (x : X) :=
  ∀ᶠ y in 𝓝 x, c x y * f x = f y

def Primitive (c : Cochain X G) (f : X → G) := ∀ x, PrimitiveAt c f x

def Flat (c : Cochain X G) := ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, PrimitiveAt c f y

theorem PrimitiveAt.pullback (p : PrimitiveAt c f x) {u : Y → X} {y : Y}
    (h : ContinuousAt u y) (e : u y = x) : PrimitiveAt (pull c u) (f ∘ u) y := by
  subst x
  exact h.eventually p

theorem PrimitiveAt.right (p : PrimitiveAt c f x) (t : G) :
    PrimitiveAt c (fun u => f u * t) x := by
  filter_upwards [p] with y u
  rw [← mul_assoc,u]

theorem PrimitiveAt.congr (p : PrimitiveAt c f x) (e : ∀ᶠ y in 𝓝 x, f y = g y) :
    PrimitiveAt c g x := by
  filter_upwards [p,e] with y h k
  rw [← e.self_of_nhds,← k,h]

theorem Primitive.compare [PreconnectedSpace X] (p : Primitive c f) (q : Primitive c g)
    (x y : X) : (f x)⁻¹ * g x = (f y)⁻¹ * g y := by
  apply Periods.constant_of_local (f := fun z => (f z)⁻¹ * g z) _ x y
  intro z
  filter_upwards [p z,q z] with t u v
  rw [← u,← v,mul_inv_rev, mul_assoc,inv_mul_cancel_left]

structure Fibre (c : Cochain X G) where
  base : X
  label : G

namespace Fibre

def follow (p : Fibre c) (x : X) : Fibre c := ⟨x,c p.base x * p.label⟩

instance : TopologicalSpace (Fibre c) where
  IsOpen U := ∀ p ∈ U, ∀ᶠ x in 𝓝 p.base, p.follow x ∈ U
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => trivial
  isOpen_inter _ _ a b p h := (a p h.1).and (b p h.2)
  isOpen_sUnion S h := by
    rintro p ⟨U,u,g⟩
    exact (h U u p g).mono fun _ v => ⟨U,u,v⟩

theorem base_continuous : Continuous (base (c := c)) := by
  apply continuous_def.mpr
  intro U a p b
  exact a.mem_nhds b

variable {U : Set X} {s : Y → Fibre c}

theorem patch_open (u : IsOpen U) (v : ∀ x ∈ U, PrimitiveAt c f x) (a : G) :
    IsOpen {p : Fibre c | p.base ∈ U ∧ (f p.base)⁻¹ * p.label = a} := by
  intro p h
  filter_upwards [u.mem_nhds h.1,v _ h.1] with x l r
  refine ⟨l,?_⟩
  change (f x)⁻¹ * (c p.base x * p.label) = a
  rw [← r,mul_inv_rev,mul_assoc,inv_mul_cancel_left,h.2]

theorem continuous (a : Continuous (base ∘ s)) (p : Primitive (pull c (base ∘ s)) (label ∘ s)) :
    Continuous s := by
  apply continuous_def.mpr
  intro S h
  apply isOpen_iff_mem_nhds.mpr
  intro y v
  have t := (a.continuousAt (x := y)).eventually (h (s y) v)
  filter_upwards [t,p y] with z d e
  have b : (s y).follow (s z).base = s z := by
    change c (s y).base (s z).base * (s y).label = (s z).label at e
    unfold follow
    rw [e]
  change s z ∈ S
  rw [← b]
  exact d

theorem primitive (h : Flat c) (a : Continuous s) :
    Primitive (pull c (base ∘ s)) (label ∘ s) := by
  intro y
  obtain ⟨f,t⟩ := h (s y).base
  obtain ⟨U,b,u,m⟩ := mem_nhds_iff.mp t
  have q := patch_open (c := c) (f := f) u (fun _ i => b i) ((f (s y).base)⁻¹ * (s y).label)
  have e := (q.preimage a).mem_nhds (x := y) ⟨m,rfl⟩
  have d := (base_continuous.comp a).continuousAt (x := y)
  filter_upwards [e,d.eventually (show ∀ᶠ x in 𝓝 (s y).base,
    c (s y).base x * f (s y).base = f x from b m)] with z w p
  have t : (f (s z).base)⁻¹ * (s z).label = (f (s y).base)⁻¹ * (s y).label := w.2
  change c (s y).base (s z).base * (s y).label = (s z).label
  simp only [Function.comp_apply] at p
  rw [← mul_inv_cancel_left (f (s y).base) (s y).label,← mul_assoc,p,← t,mul_inv_cancel_left]

end Fibre

end Jones.Arborescent.Pillow.Geometry.Holonomy
