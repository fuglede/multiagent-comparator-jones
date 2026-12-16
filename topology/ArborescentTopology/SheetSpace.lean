import ArborescentTopology.Cochains

/-!
# The translation cover attached to an additive cocycle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]

structure Sheet (c : Cochain X G) where
  base : X
  label : G

namespace Sheet

variable {c : Cochain X G}

def follow (p : Sheet c) (x : X) : Sheet c := ⟨x,p.label + c p.base x⟩

instance : TopologicalSpace (Sheet c) where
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

variable {f : X → G} {U : Set X}

/-- On a neighborhood with primitive f the sheet number is label - f. -/
theorem patch_open (u : IsOpen U) (v : ∀ x ∈ U, PotentialAt c f x) (g : G) :
    IsOpen {p : Sheet c | p.base ∈ U ∧ p.label - f p.base = g} := by
  intro p h
  filter_upwards [u.mem_nhds h.1,v _ h.1] with x a b
  refine ⟨a,?_⟩
  change p.label + c p.base x - f x = g
  rw [b,← h.2]
  abel

variable {Y : Type} [TopologicalSpace Y] {s : Y → Sheet c}

theorem continuous (a : Continuous (base ∘ s)) (p : Potential (pull c (base ∘ s)) (label ∘ s)) :
    Continuous s := by
  apply continuous_def.mpr
  intro S h
  apply isOpen_iff_mem_nhds.mpr
  intro y v
  have t := (a.continuousAt (x := y)).eventually (h (s y) v)
  filter_upwards [t,p y] with z d e
  have b : (s y).follow (s z).base = s z := by
    change c (s y).base (s z).base = (s z).label - (s y).label at e
    unfold follow
    rw [e,add_sub_cancel]
  change s z ∈ S
  rw [← b]
  exact d

theorem potential (h : Closed c) (a : Continuous s) :
    Potential (pull c (base ∘ s)) (label ∘ s) := by
  intro y
  obtain ⟨f,t⟩ := h (s y).base
  obtain ⟨U,b,u,m⟩ := mem_nhds_iff.mp t
  have q := patch_open (c := c) (f := f) u (fun _ i => b i) ((s y).label - f (s y).base)
  have e := (q.preimage a).mem_nhds (x := y) ⟨m,rfl⟩
  have d := (base_continuous.comp a).continuousAt (x := y)
  filter_upwards [e,d.eventually (show ∀ᶠ x in 𝓝 (s y).base,
    c (s y).base x = f x - f (s y).base from b m)] with z w p
  have t : (s z).label - f (s z).base = (s y).label - f (s y).base := w.2
  exact p.trans (sub_eq_sub_iff_sub_eq_sub.mp t).symm

end Sheet

end Jones.Arborescent.Pillow.Geometry.Periods
