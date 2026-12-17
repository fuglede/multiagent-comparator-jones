import ArborescentTopology.WireContraction

/-!
# The crossing gates of the board occur once per double point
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

def drawnCross (P : Index N → Space) (o : Cell N → Bool) (a : Cell N) :=
  pass true (o a) (revH P a.1) (revV P a.2) (hor a.1 a.2 false) (ver a.2 a.1 false)
    (hor a.1 a.2 true) (ver a.2 a.1 true)

theorem thread_only {α : Type} (e : α → Bool → ι) (a b) (L : List α) :
    (Strip.thread e b a L).filter Gate.real = [] := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    rw [Strip.thread,List.filter_append,ih]
    rfl

theorem gate_only (P : Index N → Space) (S o k l) :
    (drawAt P S o (.refl _) k l).filter Gate.real =
      if (k,l) ∈ hits P S then [drawnCross P o (k,l)] else [] := by
  unfold drawAt
  split
  · rename_i h
    rw [Hit.at_cross h]
    unfold drawnCross
    cases o (k,l) <;> simp only [Tile.draw,Equiv.refl_apply,pass] <;> rfl
  rename_i h
  by_cases a : here k l
  · rw [at_turn a]
    unfold Strip.turn
    split <;> rfl
  rw [no_tile a h]
  rfl

def activeCells (P : Index N → Space) (S : Set Bool) (A R : List (Index N)) :=
  (R ×ˢ A).filter (fun a => decide (a ∈ hits P S))

theorem flat_hits (P : Index N → Space) (S o) (L : List (Cell N)) :
    (L.flatMap fun a => if a ∈ hits P S then [drawnCross P o a] else []) =
      (L.filter (fun a => decide (a ∈ hits P S))).map (drawnCross P o) := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : a ∈ hits P S <;> simp [h,ih]

theorem board_only (P : Index N → Space) (S o u A R) :
    crossingsOnly (board P S o (.refl _) u A R) = (activeCells P S A R).map (drawnCross P o) := by
  have t : (rails u R A).filter Gate.real = [] := by
    simp [rails,List.filter_flatMap,thread_only]
  rw [board,crossingsOnly,List.filter_append,t,List.append_nil,activeCells,← flat_hits]
  simp only [List.filter_flatMap,drawLine,List.filter_append,thread_only,List.nil_append,gate_only]
  change _ = (R.flatMap fun k => A.map (Prod.mk k)).flatMap _
  rw [List.flatMap_assoc]
  simp only [List.flatMap_map]

theorem active_enum [NeZero N] (a : Sorted P .x A) (t : Sorted P .y R) (S) :
    (activeCells P S A R).Perm (List.ofFn fun i => ((Fintype.equivFin (Cross P S)).symm i).val) := by
  let e := (Fintype.equivFin (Cross P S)).symm
  have u : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  apply (List.perm_ext_iff_of_nodup ((t.unique.product a.unique).filter _) (List.nodup_ofFn_ofInjective u)).mpr
  rintro ⟨k,l⟩
  simp only [List.mem_filter,List.mem_product,t.all,a.all,true_and,decide_eq_true_eq,List.mem_ofFn]
  constructor
  · intro h
    obtain ⟨i,w⟩ := e.surjective ⟨(k,l),h⟩
    exact ⟨i,congrArg Subtype.val w⟩
  rintro ⟨i,r⟩
  exact r ▸ (e i).prop

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
