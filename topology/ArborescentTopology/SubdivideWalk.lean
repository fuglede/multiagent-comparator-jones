import ArborescentTopology.LabelledWalk

/-!
# Subdividing generating loops without increasing the number of independent cycles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

namespace Folding

variable {E D : List (Edge F)} {a b c o : ℕ}

/-- Adding an arbitrary labelled path costs at most one more edge
than the number of new vertices. -/
theorem add_path (x : CoprodI F) (E : List (Edge F)) (V : Finset ℕ) (a b : ℕ) :
    ∃ D U, E ⊆ D ∧ Walk D a x b ∧ V ⊆ U ∧
      (∀ w ∈ U, w ∈ V ∨ ∃ g, Walk D a g w) ∧ D.length + V.card ≤ E.length + 1 + U.card := by
  induction x using CoprodI.induction_on generalizing E V a b with
  | one =>
    let e : Edge F := ⟨a,b,false,1,Subgroup.one_mem _⟩
    exact ⟨e :: E,V,List.subset_cons_of_subset e (List.Subset.refl _),
      .step (e := e) (List.mem_cons_self ..),Finset.Subset.refl _,
      fun _ h => .inl h,by simp⟩
  | of i t =>
    let e : Edge F := ⟨a,b,i,of t,⟨t,rfl⟩⟩
    exact ⟨e :: E,V,List.subset_cons_of_subset e (List.Subset.refl _),
      .step (e := e) (List.mem_cons_self ..),Finset.Subset.refl _,
      fun _ h => .inl h,by simp⟩
  | mul x y l r =>
    obtain ⟨z,k⟩ := V.exists_notMem
    obtain ⟨D,U,d,h,j,f,p⟩ := l E (Insert.insert z V) a z
    obtain ⟨D',U',d',h',j',f',p'⟩ := r D U z b
    rw [Finset.card_insert_of_notMem k] at p
    have t := h.mono d'
    refine ⟨D',U',fun _ m => d' (d m),t.join h',fun _ m => j' (j (Finset.mem_insert_of_mem m)),?_,by omega⟩
    intro w m
    rcases f' w m with u|⟨g,v⟩
    · rcases f w u with a|⟨g,v⟩
      · rcases Finset.mem_insert.mp a with rfl|e
        · exact .inr ⟨_,t⟩
        exact .inl e
      exact .inr ⟨_,v.mono d'⟩
    exact .inr ⟨_,t.join v⟩

theorem bouquet (L : List (CoprodI F)) :
    ∃ (E : List (Edge F)) (V : Finset ℕ),
      (∀ x ∈ L, Walk E 0 x 0) ∧ (∀ w ∈ V, ∃ g, Walk E 0 g w) ∧
      E.length + 1 ≤ L.length + V.card := by
  induction L with
  | nil =>
    refine ⟨[],{0},by simp,?_,by simp⟩
    intro w m
    obtain rfl := Finset.mem_singleton.mp m
    exact ⟨_,.start _⟩
  | cons x L ih =>
    obtain ⟨E,V,u,v,t⟩ := ih
    obtain ⟨D,U,d,h,_,l,r⟩ := add_path x E V 0 0
    refine ⟨D,U,?_,?_,by rw [List.length_cons];omega⟩
    · intro y m
      rcases List.mem_cons.mp m with e|e
      · exact e.symm ▸ h
      exact (u _ e).mono d
    intro w m
    rcases l w m with a|a
    · obtain ⟨_,q⟩ := v w a
      exact ⟨_,q.mono d⟩
    exact a

/-- Only marked reachable vertices contribute to the budget. This avoids
any assumptions about isolated vertices outside the displayed walks. -/
def Budget (E : List (Edge F)) (n : ℕ) :=
  ∃ (o : ℕ) (V : Finset ℕ), Full E o ∧ (∀ w ∈ V, ∃ g, Walk E o g w) ∧
    E.length + 1 ≤ n + V.card

theorem start_budget (L : List (CoprodI F))
    (h : Subgroup.closure {x | x ∈ L} = ⊤) : ∃ E : List (Edge F), Budget E L.length := by
  obtain ⟨E,V,u,v,t⟩ := bouquet L
  have b : Subgroup.closure {x | x ∈ L} ≤ loops E 0 := (Subgroup.closure_le _).mpr (fun x m => u x m)
  rw [h] at b
  exact ⟨E,0,V,fun _ => b (Subgroup.mem_top _),v,t⟩

end Folding

end Jones.Arborescent.Pillow.Geometry.Reduced
