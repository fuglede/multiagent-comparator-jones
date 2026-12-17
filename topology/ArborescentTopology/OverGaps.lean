import ArborescentTopology.OverOrder

/-!
# Counting the gaps where agreement changes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch
attribute [local irreducible] Ball.pt hem atHeight

variable {K : Set RoundThree} {n m : ℕ}

namespace Crossings.Circuit

variable {D : Crossings K n} (C : D.Circuit) {G : Set K}

theorem mono {i j : ℕ} (a : i ≤ j) (h : j ≤ n) : C.p i ≤ C.p j := by
  rcases a.eq_or_lt with rfl|b
  · exact le_rfl
  exact (C.inc b h).le

def Gap (i : Fin n) := Set.Ioo (C.p i.val) (C.p (i.val+1))

theorem inside {i : Fin n} {u : ℝ} (a : u ∈ C.Gap i) :
    u ∈ Set.Ico (C.p 0) (C.p n) :=
  ⟨(C.mono (Nat.zero_le _) i.prop.le).trans a.1.le,a.2.trans_le (C.mono i.prop le_rfl)⟩

theorem disjoint {i j : Fin n} {u v : ℝ} (a : u ∈ C.Gap i) (b : v ∈ C.Gap j)
    (e : C.run u = C.run v) : i = j := by
  obtain rfl := C.inj (C.inside a) (C.inside b) e
  apply le_antisymm
  · by_contra! h
    exact (not_lt.mpr (C.mono h i.prop.le) (a.1.trans b.2))
  by_contra! h
  exact (not_lt.mpr (C.mono h j.prop.le) (b.1.trans a.2))

def Changes (G : Set K) (i : Fin n) : Prop :=
  ¬ (C.run (C.p i.val) ∈ G ↔ C.run (C.p (i.val+1)) ∈ G)

def Bad (G : Set K) := {i : Fin n | C.run (C.p i.val) ∉ G}

theorem hit_high (i) (t : i ≤ n) (z : 0 < n) : ∃ j, C.run (C.p i) = D.hi j := by
  rcases t.eq_or_lt with rfl|u
  · exact ⟨_,C.close.trans (C.at_hi ⟨0,z⟩)⟩
  exact ⟨_,C.at_hi ⟨i,u⟩⟩

/-- A gap with different labels at its ends contains an undercrossing
whose overcrossing is still outside the region of agreement. -/
theorem obstruction (g : D.Follows G) {i : Fin n} (d : C.Changes G i) :
    ∃ j : C.Bad G, ∃ t ∈ C.Gap i, C.run t = D.lo (C.ix j.val) := by
  let a := C.p i.val
  let b := C.p (i.val+1)
  have ab : a ≤ b := (C.inc (Nat.lt_succ_self _) i.prop).le
  let A := C.run ⁻¹' _root_.closure G
  let B := C.run ⁻¹' Gᶜ
  have v : Set.Icc a b ⊆ A ∪ B := by
    intro x _
    by_cases h : C.run x ∈ G
    · exact .inl (subset_closure h)
    exact .inr h
  have l : (Set.Icc a b ∩ A).Nonempty := by
    by_cases h : C.run a ∈ G
    · exact ⟨a,Set.left_mem_Icc.mpr ab,subset_closure h⟩
    exact ⟨b,Set.right_mem_Icc.mpr ab,subset_closure
      (show C.run b ∈ G by by_contra e;exact d (iff_of_false h e))⟩
  have r : (Set.Icc a b ∩ B).Nonempty := by
    by_cases h : C.run a ∈ G
    · exact ⟨b,Set.right_mem_Icc.mpr ab,fun e => d (iff_of_true h e)⟩
    exact ⟨a,Set.left_mem_Icc.mpr ab,h⟩
  obtain ⟨t,⟨u,w⟩,s,y⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc A B
    (isClosed_closure.preimage C.cont) (g.1.isClosed_compl.preimage C.cont) v l r
  obtain ⟨j,f,k⟩ := g.2 _ s y
  obtain ⟨j,rfl⟩ := C.ix.surjective j
  have h : j ∈ C.Bad G := by
    change C.run (C.p j.val) ∉ G
    rwa [C.at_hi]
  refine ⟨⟨_,h⟩,t,⟨u.lt_of_ne ?_,w.lt_of_ne ?_⟩,f⟩
  · intro l
    exact D.disjoint _ _ ((C.at_hi i).symm.trans ((congrArg C.run l).trans f))
  intro l
  obtain ⟨p,q⟩ := C.hit_high _ i.prop (Nat.zero_le _ |>.trans_lt i.prop)
  exact D.disjoint _ _ (q.symm.trans ((congrArg C.run l.symm).trans f))

end Crossings.Circuit

end Jones.Arborescent.Pillow.Geometry.Screen
