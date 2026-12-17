import ArborescentTopology.SeriesSummand

/-!
# Preserving a marked set when lifting the two compressions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]

def MarkedZooms {X : Type} [TopologicalSpace X] (A : Set X) :=
  ∀ a ∈ A, ∀ U : Set X, IsOpen U → a ∈ U →
    ∃ h, Zoom h a U ∧ ∀ x, h x ∈ A ↔ x ∈ A

variable {q : X → Y} {A : Set X} {B : Set Y}

omit [T1Space X] in
theorem one_marked (z : MarkedZooms B) (c : OntoOpen q) {b : X}
    (β : q b ∈ B) (pair : ∀ x, q x ≠ q b → (q x ∈ B ↔ x ∈ A))
    (j : ∀ x y, q x = q y → x = y ∨ q x = q b)
    {U : Set X} (u : IsOpen U) (t : ∀ x, q x = q b → x ∈ U) :
    ∃ f : X → X, IsOpenEmbedding f ∧ (∀ x, f x ∈ U) ∧ (∀ x, q x = q b → f x = x) ∧
      (∀ x, f x ∈ A ↔ x ∈ A) := by
  have v : Saturated q U := by
    intro x g y e
    rcases j y x e with rfl|a
    · exact g
    exact t _ a
  obtain ⟨h,m,hp⟩ := z (q b) β _ (c.descend _ u v) ⟨b,t b rfl,rfl⟩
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
    ?_,fun x d => l _ (by rw [d,m.at_center]),?_⟩
  · intro x
    obtain ⟨y,d,k⟩ := m.into (q x)
    exact v _ d _ ((e x).trans k.symm)
  intro x
  by_cases a : q x = q b
  · rw [l _ (by rw [a,m.at_center])]
  have b : q (f x) ≠ q b := by rw [e];exact mt (m.center_iff _).mp a
  rw [← pair _ b,e,hp,pair _ a]

theorem two_marked (z : MarkedZooms A) (w : MarkedZooms B) (c : OntoOpen q) {a b : X} (d : q a ≠ q b)
    (α : q a ∈ B) (β : q b ∈ B) (pair : ∀ x, q x ≠ q a → q x ≠ q b → (q x ∈ B ↔ x ∈ A))
    (j : ∀ x y, q x = q y → x = y ∨ q x = q a ∨ q x = q b)
    {U : Set X} (u : IsOpen U) (t : ∀ x, q x = q b → x ∈ U) :
    ∃ f : X → X, IsOpenEmbedding f ∧ (∀ x, f x ∈ U) ∧ (∀ x, q x = q b → f x = x) ∧
      (∀ x, f x ∈ A ↔ x ∈ A) := by
  let V := Set.range q \ {q b}
  have o : IsOpen V := c.range.sdiff isClosed_singleton
  obtain ⟨h,m,hp⟩ := w (q a) α V o ⟨⟨a,rfl⟩,d⟩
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
  have mark (x) (i : q x ≠ q a) : g x ∈ A ↔ q x ∈ B := by
    have t : q (g x) ≠ q b := by rw [e];exact (m.into _).2
    have s : q (g x) ≠ q a := by rw [e];exact mt (m.center_iff _).mp i
    rw [← pair _ s t,e,hp]
  have lift (x) (i : g x ≠ g b) : g x ∈ A ↔ x ∈ A := by
    by_cases h : q x = q a
    · rw [l x (by rw [h,m.at_center])]
    rw [mark _ h,pair _ h (mt (p _).mpr i)]
  obtain ⟨f,i,k,y,j⟩ := one_marked z (lift_open c r m e l) ((mark b d.symm).mpr β) lift v u
    (fun x c => t x ((p _).mp c))
  exact ⟨f,i,k,fun x d => y _ ((p _).mpr d),j⟩

end Jones.Arborescent.Pillow.Geometry.Brown
