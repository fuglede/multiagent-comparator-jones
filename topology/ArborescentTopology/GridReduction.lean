import ArborescentTopology.GridBoardMove

/-!
# Reduction of the column rule to contraction of the grid wires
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

variable {A B R : List (Index N)}

def Spare (i j : Index N) (S : Set Bool) := ∃ l : Index N, l.1 ∈ S ∧ l ≠ i ∧ l ≠ j

theorem no_spare (v : 1 < N) (g : ¬Spare i j S) (P : Index N → Space) : IsEmpty (Cross P S) := by
  constructor
  rintro ⟨⟨k,l⟩,a,b,c⟩
  have t (r : Index N) (m : r.1 ∈ S) : r = i ∨ r = j :=
    or_iff_not_imp_left.mpr fun w => by_contra fun e => g ⟨r,m,w,e⟩
  have e := succ_ne v k
  obtain ⟨x,y,_⟩ := Hit.indices c
  have u := t k a
  have w := t l b
  have z := t (succ k) a
  grind

variable [NeZero N] {v : 1 < N}

def Contracts (_v : 1 < N) :=
  ∀ (P : Index N → Space) (_ : Generic P) (S : Set Bool) (o : Cell N → Bool)
    (l : Index N), l.1 ∈ S → ∀ A R, Sorted P .x A → Sorted P .y R →
      Move (gridNet P S o l A R) (reading P S (signed P o))

theorem Columns.read (h : Columns P Q i j) (c : Contracts v) (g : Heights i j o z) (S : Set Bool) :
    Move (reading P S (signed P o)) (reading Q S (signed Q o)) := by
  by_cases a : Spare i j S
  · obtain ⟨l,r,x,y⟩ := a
    obtain ⟨L,u⟩ := h.left.sorted .x
    obtain ⟨R,t⟩ := h.left.sorted .y
    obtain ⟨A,B,rfl⟩ := h.split u
    exact .trans (.symm (c _ h.left S o l r _ _ u t)) (.trans (h.grid v u t x y g S)
      (c _ h.right S o l r _ _ (h.sorted u) (t.sameY h)))
  have := no_spare v a P
  have := no_spare v a Q
  refine gauss_move (e:=Equiv.equivOfIsEmpty (Cross P S) (Cross Q S)) S ?_
    (marks_inj v h.left _) (marks_inj v h.right _) (fun i => isEmptyElim i)
  exact ⟨fun i => isEmptyElim i.1,fun i => isEmptyElim i.1⟩

theorem Columns.together (h : Columns P Q i j) (c : Contracts v) (g : Heights i j o z) :
    Together (data v h.left (signed P o)) (data v h.right (signed Q o)) :=
  ⟨h.read c g _,fun _ => h.read c g _⟩

theorem Contracts.columns (c : Contracts v) : ColumnRule v := by
  intro P Q p q i j h w
  have a (P : Index N → Space) (p : Generic P) :
      data v p (alignColumns P i j) = data v p (signed P (choices P i j)) :=
    (data_agrees _ _ fun _ _ u => signed_choices p i j u).symm
  rw [a P p,a Q q,← choices_eq h]
  rcases h.columns p q w with t|t
  · exact t.together c (choices_heights p (Passed.ne w))
  rw [choices_swap P i j]
  exact t.together c (choices_heights p (Passed.ne w).symm)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
