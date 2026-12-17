import ArborescentTopology.GridPrefix

/-!
# Computing both incident edge names from the order on a component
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

variable {s : Bool} {v : 1 < N} {f t : Index N → Prop}

def readNames (P : Index N → Space) (S) :=
  sides (fun a : Cross P S => forward P a.val)

theorem name_visit (x : Cross P S × Bool) :
    visit (readNames P S x) = marks P S x := rfl

theorem on_leg {x : Cross P S × Bool} (a : arcIndex x = k) (b : x.2 = s) :
    lineCell k s (crossIndex x) ∈ hits P S := by rw [← a,← b];exact cross_hit _

variable [NeZero N] {x y : Cross P S × Bool}

theorem prefix_rank (p : Generic P) (v : 1 < N) (c : (visit x).1 = (visit y).1) (out) :
    prefixAt (arcIndex y) y.2 (terminal P (arcIndex y) y.2 (crossIndex y) out) x ↔
      rank x < rank y ∨ out = true ∧ rank x = rank y := by
  have t : rank x = rank y ↔ x = y := by
    refine ⟨fun h => visit_inj v p S (Prod.ext c ?_),fun e => by rw [e]⟩
    rw [← (rank_valid x).2,← (rank_valid y).2,h]
  rw [prefixAt,rank_lt x y c,t]
  by_cases a : arcIndex x = arcIndex y
  · rw [moment_order a out]
    have w : moment x = moment y ↔ x = y := by
      refine ⟨fun e => visit_inj v p S ?_,fun e => by rw [e]⟩
      rw [visit_piece,visit_piece,a,e]
    rw [w]
    tauto
  have g : x ≠ y := fun e => a (by rw [e])
  simp only [a,g,false_and,and_false,or_false]

def legName (P : Index N → Space) (k : Index N) (s : Bool) (a : k.1 ∈ S) (f : Index N → Prop) :=
  lastEdge (marks P S) (rank ∘ readNames P S) a (prefixAt k s f ∘ readNames P S)

theorem mark_ranks (P : Index N → Space) (S) :
    Ranks (marks P S) (rank ∘ readNames P S) := fun _ => rank_valid _

theorem leg_congr (v : 1 < N) (p : Generic P) (a : k.1 ∈ S)
    (h : ∀ l, lineCell k s l ∈ hits P S → (f l ↔ t l)) :
    legName P k s a f = legName P k s a t := by
  apply last_congr (marks_inj v p _) (mark_ranks P S) _
  intro x _
  simp only [Function.comp_apply,prefixAt]
  exact or_congr_right (and_congr_right (fun e =>
    or_congr_right (and_congr_right (fun q => h _ (on_leg e q)))))

theorem leg_directed (v : 1 < N) (p : Generic P) (x : Cross P S × Bool)
    (a : (arcIndex (readNames P S x)).1 ∈ S) :
    let y := readNames P S x
    let l := arcIndex y
    let e := fun out => legName P l y.2 a (terminal P l y.2 (crossIndex y) out)
    e true = Sum.inl x ∧ e false = Sum.inl ((order (marks P S)).symm x) := by
  have c := (arc_first (readNames P S x)).symm
  have u := marks_inj v p S
  have r := mark_ranks P S
  constructor
  · refine LastAt.unique u r (last_spec ..) (LastAt.after r c ?_)
    intro i e
    have j := prefix_rank (x:=readNames P S i) p v (e.trans c.symm) true
    simp only [true_and,← le_iff_lt_or_eq] at j
    exact j
  refine LastAt.unique u r (last_spec ..) (LastAt.before u r c ?_)
  intro i e
  have j := prefix_rank (x:=readNames P S i) p v (e.trans c.symm) false
  simp only [Bool.false_eq_true,false_and,or_false] at j
  exact j

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
