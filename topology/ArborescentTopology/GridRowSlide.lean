import ArborescentTopology.GridRowTypes

/-!
# Every row of a rectangular projection satisfies the local slide law
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

def RowSlide (P Q : Index N → Space) (S : Set Bool) (i j k : Index N)
    (o : Cell N → Bool) (z : Bool) :=
  ∀ ι : Type,
    Slide ι (atTile P S o k i) (atTile P S o k j) (atTile Q S o k j) (atTile Q S o k i)
      (bridge P S i j z (yBefore P k)) (bridge P S i j z (yThrough P k))

theorem row_free (h : Columns P Q i j) (g : Heights i j o z) (S : Set Bool)
    (a : ¬here k i) (b : ¬here k j) : RowSlide P Q S i j k o z := by
  intro ι
  obtain ⟨r,s⟩ := lit_equal h.left a S
  obtain ⟨t,u⟩ := lit_equal h.left b S
  simp only [at_site a,at_site b,bridge,r,s,t,u,← h.live,← h.revV,← h.revH (.inl a),
    ← h.off (.inl ⟨a,b⟩),h.across a b]
  exact transit ι _ _ _ _ _ _ _ _ _ _ fun _ _ _ => g.free k a b

theorem row_first (v : 1 < N) (h : Columns P Q i j) (g : Heights i j o z) (S : Set Bool)
    (a : here k i) (b : ¬here k j) : RowSlide P Q S i j k o z := by
  intro ι
  obtain ⟨r,s⟩ := lit_here v h.left a S
  obtain ⟨t,u⟩ := lit_equal h.left b S
  simp only [at_turn a,at_site b,bridge,r,s,t,u,← h.live,← h.revV,← h.revH (.inr b),
    h.starts v a b,h.symm.ends v b a,← h.turn (.inr b),← h.top,g.first k a b]
  exact Strip.attach ι _ _ _ _ _ _ _ _ _ (face_turn ..)

theorem row_second (v : 1 < N) (h : Columns P Q i j) (g : Heights i j o z) (S : Set Bool)
    (a : ¬here k i) (b : here k j) : RowSlide P Q S i j k o z := by
  intro ι
  obtain ⟨r,s⟩ := lit_equal h.left a S
  obtain ⟨t,u⟩ := lit_here v h.left b S
  simp only [at_site a,at_turn b,bridge,r,s,t,u,← h.live,← h.revV,← h.revH (.inl a),
    h.ends v a b,h.symm.starts v b a,← h.turn (.inl a),← h.top,g.second k a b]
  exact attach_second ι _ _ _ _ _ _ _ _ _ (face_turn ..)

theorem row_both (v : 1 < N) (h : Columns P Q i j) (z : Bool) (S o)
    (a : here k i) (b : here k j) : RowSlide P Q S i j k o z := by
  intro ι
  obtain ⟨r,s⟩ := lit_here v h.left a S
  obtain ⟨t,u⟩ := lit_here v h.left b S
  obtain ⟨m,n⟩ := turned_in h v a b
  obtain ⟨e,f⟩ := turned_in h.symm v b a
  simp only [at_turn a,at_turn b,bridge,r,s,t,u,m,n,e,f,← h.top]
  exact join_turns ι _ _ _ _ _ _ _ (paired_tops v a b h.ne)

theorem Columns.row (h : Columns P Q i j) (v : 1 < N) (g : Heights i j o z) (S k) :
    RowSlide P Q S i j k o z := by
  by_cases a : here k i <;> by_cases b : here k j
  · exact row_both v h z S o a b
  · exact row_first v h g S a b
  · exact row_second v h g S a b
  exact row_free h g S a b

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
