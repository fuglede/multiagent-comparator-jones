import ArborescentTopology.InsideMove

/-!
# Straightening a collapse to the ball while retaining the boundary map
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

variable {X : Type} [MetricSpace X] [CompactSpace X]

def Cellular (A : Set X) := ∀ U : Set X, IsOpen U → A ⊆ U →
  ∃ f : Space → X, IsOpenEmbedding f ∧ Set.range f ⊆ U ∧ A ⊆ Set.range f

theorem origin_inside : origin ∈ Ball.edgeᶜ := by
  apply (off_edge _).mpr
  norm_num [origin,squares]

theorem edge_closed : IsClosed Ball.edge :=
  isClosed_eq level_continuous continuous_const

omit [CompactSpace X] in
theorem Cellular.embeds {A : Set X} (v : Cellular A) :
    ∃ i : Ball → X, Continuous i ∧ Function.Injective i := by
  obtain ⟨f,e,_⟩ := v Set.univ isOpen_univ (Set.subset_univ _)
  have h := e.toIsEmbedding.comp (IsEmbedding.subtypeVal (p := fun p : Space => squares p ≤ 1))
  exact ⟨_,h.continuous,h.injective⟩

theorem cellular_ball {f : X → Ball} (c : Continuous f) (s : Function.Surjective f)
    (u : ∀ x y, f x = f y → f x ≠ origin → x = y)
    (k : Cellular (f ⁻¹' {origin})) :
    ∃ g : X ≃ₜ Ball, ∀ x, f x ∈ Ball.edge → g x = f x := by
  obtain ⟨w,d⟩ := s origin
  obtain ⟨i,a,b⟩ := k.embeds
  have t (x : X) : i (f x) = i (f w) ↔ f x = origin := by rw [b.eq_iff,d]
  have z : IsCompact (f ⁻¹' {origin}) := (isClosed_singleton.preimage c).isCompact
  let D : Collapse.Data X := {
    q := i ∘ f
    continuous := a.comp c
    center := w
    marked := Set.univ
    boundary := f ⁻¹' Ball.edge
    inside := trivial
    separated := fun x j l => origin_inside (((t x).mp l) ▸ (show f x ∈ Ball.edge from j))
    unique := fun x y l n => u _ _ (b l) (mt (t x).mpr n)
    shrink := by
      intro U W o h p r
      obtain ⟨l,e,g,m⟩ := k (U ∩ f ⁻¹' Ball.edgeᶜ)
        (o.inter (edge_closed.isOpen_compl.preimage c))
        (fun x j => ⟨h x ((t x).mpr j),by
          change f x ∈ Ball.edgeᶜ
          rw [show f x = origin from j]
          exact origin_inside⟩)
      obtain ⟨y,j,n,v⟩ := shrink_cell z (show w ∈ f ⁻¹' {origin} from d) e m p r
      refine ⟨y,j,fun _ => Iff.rfl,?_,?_,fun x l => v ((t x).mp l)⟩
      · exact fun x h => n x (fun a => (g a).2 h)
      exact fun x h => n x (fun a => h (g a).1) }
  obtain ⟨g,e⟩ := common_quotient (.of_surjective_continuous D.onto D.limit_continuous)
    (.of_surjective_continuous s c)
    (fun x y => (D.fibers x y).trans b.eq_iff)
  exact ⟨g,fun x h => (congrArg g (D.limit_edge (x := x) h).symm).trans (e x)⟩

end Jones.Arborescent.Pillow.Geometry.Brown
