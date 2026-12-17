import ArborescentTopology.LiftCollapse

/-!
# Open cells about the exceptional fibres of a two-point collapse
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]

def Zooms (X : Type) [TopologicalSpace X] :=
  ∀ a : X, ∀ U : Set X, IsOpen U → a ∈ U → ∃ h, Zoom h a U

variable {q : X → Y}

omit [T1Space X] in
theorem one_fibre (z : Zooms Y) (c : OntoOpen q) {b : X}
    (j : ∀ x y, q x = q y → x = y ∨ q x = q b)
    {U : Set X} (u : IsOpen U) (t : ∀ x, q x = q b → x ∈ U) :
    ∃ f : X → X, IsOpenEmbedding f ∧ (∀ x, f x ∈ U) ∧ (∀ x, q x = q b → f x = x) := by
  have v : Saturated q U := by
    intro x g y e
    rcases j y x e with rfl|a
    · exact g
    exact t _ a
  obtain ⟨h,m⟩ := z (q b) _ (c.descend _ u v) ⟨b,t b rfl,rfl⟩
  obtain ⟨f,e,l⟩ := m.lift (Set.image_subset_range q U)
  have r : Regular q (q b) (q '' U) :=
    fun x y _ k d => (j x y d).resolve_right k
  have w := lift_open c r m e l
  have a : Function.Injective f := by
    intro x y g
    rcases (lift_eq r m e l x y).mp g with g|⟨d,k⟩
    · exact g
    exact (j x y d).resolve_right k
  have p : IsOpenMap f :=
    fun V i => w.descend _ i (fun _ t _ k => (a k).symm ▸ t)
  refine ⟨f,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨w.continuous,a,p⟩,
    ?_,fun x d => l _ (by rw [d,m.at_center])⟩
  intro x
  obtain ⟨y,d,k⟩ := m.into (q x)
  exact v _ d _ ((e x).trans k.symm)

theorem two_fibres (z : Zooms X) (w : Zooms Y) (c : OntoOpen q) {a b : X} (d : q a ≠ q b)
    (j : ∀ x y, q x = q y → x = y ∨ q x = q a ∨ q x = q b)
    {U : Set X} (u : IsOpen U) (t : ∀ x, q x = q b → x ∈ U) :
    ∃ f : X → X, IsOpenEmbedding f ∧ (∀ x, f x ∈ U) ∧ (∀ x, q x = q b → f x = x) := by
  let V := Set.range q \ {q b}
  have o : IsOpen V := c.range.sdiff isClosed_singleton
  obtain ⟨h,m⟩ := w (q a) V o ⟨⟨a,rfl⟩,d⟩
  obtain ⟨g,e,l⟩ := m.lift (Set.sdiff_subset)
  have r : Regular q (q a) V := by
    intro x y v k b
    exact (j x y b).resolve_right (fun h => h.elim k v.2)
  have v : ∀ x y, g x = g y → x = y ∨ g x = g b := by
    intro x y k
    rcases (lift_eq r m e l _ _).mp k with k|⟨k,i⟩
    · exact .inl k
    rcases (j x y k).imp_right (fun v => v.resolve_left i) with k|k
    · exact .inl k
    exact .inr ((lift_eq r m e l _ _).mpr (.inr ⟨k,i⟩))
  have p (x) : g x = g b ↔ q x = q b := by
    rw [lift_eq r m e l]
    refine ⟨fun h => h.elim (congrArg q) And.left,?_⟩
    intro h
    exact .inr ⟨h,h.symm ▸ d.symm⟩
  obtain ⟨f,i,k,y⟩ := one_fibre z (lift_open c r m e l) v u (fun x c => t x ((p _).mp c))
  exact ⟨f,i,k,fun x d => y _ ((p _).mpr d)⟩

end Jones.Arborescent.Pillow.Geometry.Brown
