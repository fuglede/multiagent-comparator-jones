import ArborescentTopology.ShrinkLimit
import ArborescentTopology.ThreeSphere

/-!
# Lifting a local compression through a quotient with distinguished fibres
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

/- The two lifts used below follow M. Brown, A proof of the generalized
Schoenflies theorem, Theorems 3 and 4. We work in a punctured sphere
and use open embeddings which agree with the identity near one fibre. -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Saturated (q : X → Y) (U : Set X) := ∀ x ∈ U, ∀ y, q y = q x → y ∈ U

structure OntoOpen (q : X → Y) : Prop where
  continuous : Continuous q
  descend : ∀ U, IsOpen U → Saturated q U → IsOpen (q '' U)

variable {q : X → Y} {a : Y} {O : Set Y}

theorem OntoOpen.range (c : OntoOpen q) : IsOpen (Set.range q) := by
  rw [← Set.image_univ]
  exact c.descend _ isOpen_univ (fun _ _ _ _ => trivial)

/-- No point of O other than a has more than one preimage. -/
def Regular (q : X → Y) (a : Y) (O : Set Y) :=
  ∀ x y, q x ∈ O → q x ≠ a → q x = q y → x = y

structure Zoom (h : Y → Y) (a : Y) (O : Set Y) : Prop where
  embedding : IsOpenEmbedding h
  into : ∀ y, h y ∈ O
  fixed : ∃ U : Set Y, IsOpen U ∧ a ∈ U ∧ ∀ y ∈ U, h y = y

variable {h : Y → Y}

theorem Zoom.at_center (z : Zoom h a O) : h a = a := by
  obtain ⟨_,_,u,m⟩ := z.fixed
  exact m a u

theorem Zoom.center_iff (z : Zoom h a O) (y) : h y = a ↔ y = a := by
  conv_lhs => rhs; rw [← z.at_center]
  exact z.embedding.injective.eq_iff

omit [TopologicalSpace X] in
theorem Zoom.lift (z : Zoom h a O) (d : O ⊆ Set.range q) :
    ∃ f : X → X, (∀ x, q (f x) = h (q x)) ∧ ∀ x, h (q x) = q x → f x = x := by
  have t (x : X) : ∃ y, q y = h (q x) ∧ (h (q x) = q x → y = x) := by
    by_cases b : h (q x) = q x
    · exact ⟨x,b.symm,fun _ => rfl⟩
    obtain ⟨y,e⟩ := d (z.into (q x))
    exact ⟨y,e,fun k => (b k).elim⟩
  choose f j k using t
  exact ⟨f,j,k⟩

variable {f : X → X} (c : OntoOpen q) (r : Regular q a O) (o : IsOpen O)
    (z : Zoom h a O) (e : ∀ x, q (f x) = h (q x)) (l : ∀ x, h (q x) = q x → f x = x)

omit [TopologicalSpace X] in
include r z e l in
theorem lift_eq (x y) : f x = f y ↔ x = y ∨ q x = q y ∧ q x ≠ a := by
  constructor
  · intro b
    have d := z.embedding.injective ((e x).symm.trans ((congrArg q b).trans (e y)))
    by_cases k : q x = a
    · rw [l x (by rw [k,z.at_center]),l y (by rw [← d,k,z.at_center])] at b
      exact .inl b
    exact .inr ⟨d,k⟩
  rintro (rfl|⟨d,k⟩)
  · rfl
  exact r _ _ (by rw [e];exact z.into _) (by rw [e];exact mt (z.center_iff _).mp k) (by rw [e,e,d])

variable [T1Space Y]

include c r o z e l in
theorem lift_continuous : Continuous f := by
  obtain ⟨V,v,w,p⟩ := z.fixed
  refine continuous_def.mpr fun U u => isOpen_iff_mem_nhds.mpr ?_
  intro x b
  change f x ∈ U at b
  by_cases k : q x = a
  · have j : q x ∈ V := k.symm ▸ w
    rw [l x (p _ j)] at b
    filter_upwards [u.mem_nhds b,(v.preimage c.continuous).mem_nhds j] with y m n
    exact show f y ∈ U by rwa [l y (p _ n)]
  let W := U ∩ q ⁻¹' (O \ {a})
  have g : IsOpen W := u.inter ((o.sdiff isClosed_singleton).preimage c.continuous)
  have t : Saturated q W := by
    intro i u j d
    rwa [r _ _ u.2.1 u.2.2 d.symm] at u
  have n : h (q x) ∈ q '' W :=
    ⟨f x,⟨b,by
      change q (f x) ∈ O \ {a}
      rw [e]
      exact ⟨z.into _,mt (z.center_iff _).mp k⟩⟩,e x⟩
  have s := (c.descend _ g t).preimage (z.embedding.continuous.comp c.continuous)
  filter_upwards [s.mem_nhds n] with y m
  obtain ⟨i,u,d⟩ := m
  exact (t i u (f y) ((e y).trans d.symm)).1

include c r z e l in
theorem lift_open : OntoOpen f := by
  have o' := z.embedding.isOpen_range
  have r' : Regular q a (Set.range h) := by
    rintro i j ⟨y,d⟩
    exact r _ _ (d ▸ z.into y)
  have z' : Zoom h a (Set.range h) := ⟨z.embedding,fun _ => ⟨_,rfl⟩,z.fixed⟩
  refine ⟨lift_continuous c r' o' z' e l,?_⟩
  intro U u t
  obtain ⟨V,v,w,p⟩ := z.fixed
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,b,rfl⟩
  by_cases k : q x = a
  · have j : q x ∈ V := k.symm ▸ w
    rw [l x (p _ j)]
    filter_upwards [u.mem_nhds b,(v.preimage c.continuous).mem_nhds j] with y m n
    exact ⟨y,m,l y (p _ n)⟩
  let W := U ∩ q ⁻¹' {a}ᶜ
  have g : IsOpen W := u.inter (isOpen_compl_singleton.preimage c.continuous)
  have i : Saturated q W := by
    intro y d j m
    have n : q j ≠ a := m.symm ▸ (show q y ≠ a from d.2)
    exact ⟨t _ d.1 _ ((lift_eq r z e l _ _).mpr (.inr ⟨m,n⟩)),n⟩
  have n : q (f x) ∈ h '' (q '' W) := ⟨q x,⟨x,⟨b,k⟩,rfl⟩,(e x).symm⟩
  have s := (z.embedding.isOpenMap _ (c.descend _ g i)).preimage c.continuous
  filter_upwards [s.mem_nhds n] with y m
  obtain ⟨_,⟨j,d,rfl⟩,a'⟩ := m
  refine ⟨j,d.1,r _ _ (by rw [e];exact z.into _) ?_ ((e j).trans a')⟩
  rw [e]
  exact mt (z.center_iff _).mp d.2

end Jones.Arborescent.Pillow.Geometry.Brown
