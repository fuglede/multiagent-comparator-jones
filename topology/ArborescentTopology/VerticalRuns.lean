import ArborescentTopology.TiledNeighborhood

/-!
# A cover of a tiled plane set by maximal vertical rectangles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

def column (H : Set Plane) (r : ℝ) (a : ℤ) := {y | ∀ x ∈ strip r a, (x,y) ∈ H}

def run (H : Set Plane) (r : ℝ) (i : Index) :=
  strip r i.1 ×ˢ connectedComponentIn (column H r i.1) (i.2*r)

def cover (H : Set Plane) (r : ℝ) := run H r '' {i | tile r i ⊆ H}

variable {H : Set Plane} {r : ℝ} {a : ℤ} {i j : Index}

theorem run_inside (H r i) : run H r i ⊆ H :=
  fun _ m => connectedComponentIn_subset _ _ m.2 _ m.1

theorem in_column (s : tile r i ⊆ H) : strip r i.2 ⊆ column H r i.1 :=
  fun _ m _ b => s (show (_,_) ∈ tile r i from ⟨b,m⟩)

theorem in_run (d : 0 < r) (s : tile r i ⊆ H) : tile r i ⊆ run H r i :=
  prod_mono Subset.rfl (isPreconnected_Icc.subset_connectedComponentIn
    (left_mem_Icc.mpr (strip_lt d _).le) (in_column s))

theorem column_compact (d : 0 < r) (k : IsCompact H) (a : ℤ) : IsCompact (column H r a) := by
  apply (k.image continuous_snd).of_isClosed_subset
  · rw [column,ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => k.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact fun y m => ⟨_,m _ (left_mem_Icc.mpr (strip_lt d a).le),rfl⟩

theorem run_rect (d : 0 < r) (k : IsCompact H) (s : tile r i ⊆ H) : Rect (run H r i) := by
  let Y := column H r i.1
  let T := connectedComponentIn Y (i.2*r)
  have m : i.2*r ∈ Y := in_column s (left_mem_Icc.mpr (strip_lt d _).le)
  have v : IsCompact T := by
    have := isCompact_iff_compactSpace.mp (column_compact d k i.1)
    rw [show T = _ from connectedComponentIn_eq_image m]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have n : T.Nonempty := ⟨_,mem_connectedComponentIn m⟩
  obtain ⟨a,p,l⟩ := v.exists_isMinOn n continuous_id.continuousOn
  obtain ⟨b,q,u⟩ := v.exists_isMaxOn n continuous_id.continuousOn
  have e : T = Icc a b :=
    Subset.antisymm (fun _ x => ⟨l x,u x⟩) (isPreconnected_connectedComponentIn.ordConnected.out p q)
  exact ⟨_,_,a,b,congrArg (fun S => strip r i.1 ×ˢ S) e⟩

theorem run_eq {x} (u : x ∈ run H r i) (v : x ∈ run H r j) (h : i.1 = j.1) :
    run H r i = run H r j := by
  unfold run
  rw [connectedComponentIn_eq u.2,connectedComponentIn_eq v.2,h]

theorem cover_no_triple (d : 0 < r) (H) : NoTriple (cover H r) := by
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ _ ⟨k,_,rfl⟩ x a b c
  rcases strip_three d a.1 b.1 c.1 with h|h|h
  · exact .inl (run_eq a b h)
  · exact .inr (.inl (run_eq a c h))
  exact .inr (.inr (run_eq b c h))

theorem cover_finite (d : 0 < r) (k : IsCompact H) : (cover H r).Finite := by
  apply Finite.image
  apply (finite_hits d k).subset
  intro i h
  obtain ⟨x,l⟩ := tile_inside d i
  exact ⟨x,interior_subset l,h (interior_subset l)⟩

theorem cover_union (d : 0 < r) (t : Tiled r H) : ⋃₀ cover H r = H := by
  refine Subset.antisymm (sUnion_subset ?_) ?_
  · rintro _ ⟨i,_,rfl⟩
    exact run_inside H _ _
  intro x m
  obtain ⟨i,v,w⟩ := t _ m
  exact ⟨_,⟨i,w,rfl⟩,in_run d w v⟩

theorem Tiled.shrink (d : 0 < r) (t : Tiled r H) (k : IsCompact H)
    (c : IsConnected H) (b : IsConnected Hᶜ) : Shrinkable H := by
  have a : ∀ A ∈ cover H r, Rect A ∧ (interior A).Nonempty := by
    rintro _ ⟨i,s,rfl⟩
    exact ⟨run_rect d k s,(tile_inside d i).mono (interior_mono (in_run d s))⟩
  have m := separate (cover_finite d k) (fun _ h => (a _ h).1.compact.isClosed)
    (fun _ h => (a _ h).1.connected) (cover_no_triple d H)
    (by rw [cover_union d t];exact logs k b)
  have h := shrink_tree (cover_finite d k) a m (by rwa [cover_union d t])
  rwa [cover_union d t] at h

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
