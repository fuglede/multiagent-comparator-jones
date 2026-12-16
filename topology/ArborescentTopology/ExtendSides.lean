import ArborescentTopology.LocalExtension

/-!
# Extending a map into a union, with a prescribed extension on the dividing set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

theorem paste {K L : Set S} (k : IsClosed K) (l : IsClosed L) {f g : S → X}
    (h : ContinuousOn f K) (j : ContinuousOn g L) (e : Set.EqOn f g (K ∩ L)) :
    ∃ r : S → X, ContinuousOn r (K ∪ L) ∧ Set.EqOn r f K ∧ Set.EqOn r g L := by
  classical
  let r (a : S) := if a ∈ K then f a else g a
  have p : Set.EqOn r f K := fun _ a => ite_eq_left a
  have q : Set.EqOn r g L := by
    intro x a
    by_cases b : x ∈ K
    · exact (p b).trans (e ⟨b,a⟩)
    exact ite_eq_right b
  exact ⟨r,(h.congr p).union_of_isClosed (j.congr q) k l,p,q⟩

theorem closed_part {K : Set S} (k : IsClosed K) {f : S → X}
    (h : ContinuousOn f K) {T : Set X} (j : IsClosed T) : IsClosed (f ⁻¹' T ∩ K) := by
  obtain ⟨_,u,e⟩ := continuousOn_iff_isClosed.mp h _ j
  rw [e]
  exact u.inter k

theorem Extends.prescribe [NormalSpace S] {U V : Set X} (p : Extends U V)
    {K L : Set S} (k : IsClosed K) (l : IsClosed L) {f g : S → X}
    (h : ContinuousOn f K) (j : Continuous g) (a : Set.MapsTo f K U) (b : ∀ t, g t ∈ U)
    (e : Set.EqOn f g (K ∩ L)) :
    ∃ r : S → X, Continuous r ∧ (∀ t, r t ∈ V) ∧ Set.EqOn r f K ∧ Set.EqOn r g L := by
  obtain ⟨u,v,w,z⟩ := paste k l h j.continuousOn e
  have m : Set.MapsTo u (K ∪ L) U := by
    rintro x (d|d)
    · rw [w d]; exact a d
    rw [z d]; exact b x
  obtain ⟨r,c,d,t⟩ := p (k.union l) u v m
  exact ⟨r,c,d,fun _ i => (t (.inl i)).trans (w i),fun _ i => (t (.inr i)).trans (z i)⟩

theorem extend_union {U W A B V : Set X} (p : Extends A V) (q : Extends B V)
    (r : Extends (U ∩ W) (A ∩ B)) (d : X → ℝ) (c : Continuous d)
    (a : ∀ x ∈ U, d x ≤ 0 → x ∈ A) (b : ∀ x ∈ U, 0 ≤ d x → x ∈ B)
    (z : ∀ x, d x = 0 → x ∈ W) : Extends U V := by
  intro S _ _ K k f h j
  let u : C(K,ℝ) := ⟨_,(c.comp_continuousOn h).domRestrict⟩
  obtain ⟨l,e⟩ := u.exists_restrict_eq k
  have t {x} (i : x ∈ K) : l x = d (f x) := DFunLike.congr_fun e ⟨x,i⟩
  let F := {x | l x ≤ 0}
  let R := {x | 0 ≤ l x}
  let J := {x | l x = 0}
  have s : IsClosed F := isClosed_le l.continuous continuous_const
  have m : IsClosed R := isClosed_le continuous_const l.continuous
  have n : IsClosed J := isClosed_eq l.continuous continuous_const
  obtain ⟨g,i,o,v⟩ := r (k.inter n) f (h.mono Set.inter_subset_left)
    (fun x y => ⟨j y.1,z _ ((t y.1).symm.trans y.2)⟩)
  obtain ⟨f₁,c₁,m₁,l₁,w₁⟩ := p.prescribe (k.inter s) n (h.mono Set.inter_subset_left) i
    (fun x y => a _ (j y.1) ((t y.1) ▸ (show l x ≤ 0 from y.2))) (fun x => (o x).1)
    (fun _ y => (v ⟨y.1.1,y.2⟩).symm)
  obtain ⟨f₂,c₂,m₂,l₂,w₂⟩ := q.prescribe (k.inter m) n (h.mono Set.inter_subset_left) i
    (fun x y => b _ (j y.1) ((t y.1) ▸ (show 0 ≤ l x from y.2))) (fun x => (o x).2)
    (fun _ y => (v ⟨y.1.1,y.2⟩).symm)
  have both (x) : x ∈ F ∨ x ∈ R := le_total (l x) 0
  have full : F ∪ R = Set.univ := Set.eq_univ_of_forall both
  have u₀ : Set.EqOn f₁ f₂ (F ∩ R) := by
    intro x y
    have d : x ∈ J := le_antisymm y.1 y.2
    exact (w₁ d).trans (w₂ d).symm
  obtain ⟨F₀,h₀,o₁,o₂⟩ := paste s m c₁.continuousOn c₂.continuousOn u₀
  rw [full,continuousOn_univ] at h₀
  refine ⟨F₀,h₀,?_,?_⟩
  · intro x
    rcases both x with l|l
    · rw [o₁ l]; exact m₁ x
    rw [o₂ l]; exact m₂ x
  intro x y
  rcases both x with l|l
  · exact (o₁ l).trans (l₁ ⟨y,l⟩)
  exact (o₂ l).trans (l₂ ⟨y,l⟩)

end Jones.Arborescent.Pillow.Geometry.Periods
