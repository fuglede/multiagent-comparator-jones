import ArborescentTopology.CyclicFirst
import ArborescentTopology.ExtensionImports

/-!
# Extending maps with small image from closed sets in normal spaces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

def Extends (U V : Set X) : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [NormalSpace S] {K : Set S}, IsClosed K →
    ∀ f : S → X, ContinuousOn f K → Set.MapsTo f K U →
      ∃ g : S → X, Continuous g ∧ (∀ t, g t ∈ V) ∧ Set.EqOn g f K

def LocalExtension (X : Type) [TopologicalSpace X] :=
  ∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ U ∈ 𝓝 x, Extends U V

theorem Extends.mono {U V A : Set X} (h : Extends U V) (a : A ⊆ U) : Extends A V := by
  intro S _ _ K k f p e
  exact h k f p (fun _ z => a (e z))

theorem Extends.enlarge {U V A : Set X} (h : Extends U V) (a : V ⊆ A) : Extends U A := by
  intro S _ _ K k f p e
  obtain ⟨g,b,r,l⟩ := h k f p e
  exact ⟨g,b,fun t => a (r t),l⟩

theorem real_extension : LocalExtension ℝ := by
  intro x V h
  obtain ⟨ε,d,j⟩ := Metric.mem_nhds_iff.mp h
  have n := Metric.ball_mem_nhds x d
  rw [Real.ball_eq_Ioo] at j n
  refine ⟨_,n,?_⟩
  intro S _ _ K k f p e
  let a : C(K,ℝ) := ⟨_,p.domRestrict⟩
  obtain ⟨b,t,u⟩ := a.exists_restrict_eq_forall_mem_of_closed
    (fun z => e z.prop) ⟨x,mem_of_mem_nhds n⟩ k
  exact ⟨b,b.continuous,fun i => j (t i),fun i l => DFunLike.congr_fun u ⟨i,l⟩⟩

namespace LocalExtension

theorem prod (h : LocalExtension X) (k : LocalExtension Y) : LocalExtension (X × Y) := by
  rintro ⟨x,y⟩ V t
  rw [nhds_prod_eq] at t
  obtain ⟨A,a,B,b,j⟩ := mem_prod_iff.mp t
  obtain ⟨U,u,p⟩ := h x A a
  obtain ⟨W,w,q⟩ := k y B b
  refine ⟨U ×ˢ W,prod_mem_nhds u w,?_⟩
  intro S _ _ K l f c e
  obtain ⟨r,d,g,i⟩ := p l (Prod.fst ∘ f) c.fst (fun _ z => (e z).1)
  obtain ⟨s,m,n,o⟩ := q l (Prod.snd ∘ f) c.snd (fun _ z => (e z).2)
  exact ⟨_,d.prodMk m,fun t => j ⟨g t,n t⟩,fun _ z => Prod.ext (i z) (o z)⟩

theorem section_at (h : LocalExtension X) {p : X → Y} (k : Continuous p)
    {y : Y} {U : Set Y} (t : U ∈ 𝓝 y) {f : Y → X} (c : ContinuousOn f U)
    (d : ∀ z ∈ U, p (f z) = z) (V : Set Y) (j : V ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 y, Extends W V := by
  have a : p ⁻¹' V ∈ 𝓝 (f y) := k.continuousAt (by rwa [d _ (mem_of_mem_nhds t)])
  obtain ⟨A,b,e⟩ := h _ _ a
  refine ⟨U ∩ f ⁻¹' A,inter_mem t ((c.continuousAt t) b),?_⟩
  intro S _ _ K l g u r
  obtain ⟨F,m,n,o⟩ := e l (f ∘ g) (c.comp u (fun _ z => (r z).1)) (fun _ z => (r z).2)
  refine ⟨p ∘ F,k.comp m,n,?_⟩
  intro i z
  exact (congrArg p (o z)).trans (d _ (r z).1)

theorem retract (h : LocalExtension X) {p : X → Y} (k : Continuous p)
    {f : Y → X} (c : Continuous f) (d : Function.LeftInverse p f) : LocalExtension Y :=
  fun _ => h.section_at k univ_mem c.continuousOn (fun z _ => d z)

theorem embedded (h : LocalExtension X) {i : X → Y} (k : IsEmbedding i)
    {y : Y} (r : y ∈ Set.range i) {V : Set Y} (j : V ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 y, Extends (W ∩ Set.range i) (V ∩ Set.range i) := by
  obtain ⟨x,rfl⟩ := r
  have : Nonempty X := ⟨x⟩
  obtain ⟨A,b,p⟩ := h x _ (k.continuous.continuousAt j)
  rw [k.isInducing.nhds_eq_comap,mem_comap] at b
  obtain ⟨U,u,v⟩ := b
  refine ⟨U,u,?_⟩
  intro S _ _ K l f c e
  let g := Function.invFun i ∘ f
  have a : Set.EqOn (i ∘ g) f K := by
    intro z t
    obtain ⟨w,d⟩ := (e t).2
    simp [g,← d,Function.leftInverse_invFun k.injective w]
  obtain ⟨F,m,n,o⟩ := p l g (k.continuousOn_iff.mpr (c.congr a)) (fun z t =>
    v (show (i ∘ g) z ∈ U from (a t).symm ▸ (e t).1))
  exact ⟨i ∘ F,k.continuous.comp m,fun t => ⟨n t,_,rfl⟩,fun z t => (congrArg i (o t)).trans (a t)⟩

end LocalExtension

end Jones.Arborescent.Pillow.Geometry.Periods
