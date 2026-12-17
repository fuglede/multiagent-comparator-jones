import ArborescentTopology.GridPrefixRank

/-!
# Matching the names across corners and around the end of a component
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

variable [NeZero N]

theorem succ_val (v : 1 < N) (k : Index N) : (succ k).2.val = k.2.val + 1 ∨
    (succ k).2.val = 0 ∧ k.2.val + 1 = N := by
  have : Fact (1 < N) := ⟨v⟩
  have e : (succ k).2 = k.2 + 1 := by simp [succ,add]
  rw [e,ZMod.val_add,ZMod.val_one]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt k.2)) with h|h
  · exact .inl (Nat.mod_eq_of_lt h)
  exact .inr ⟨by rw [show k.2.val + 1 = N from h,Nat.mod_self],h⟩

theorem leg_middle (v : 1 < N) (p : Generic P) (a : k.1 ∈ S) :
    legName P k false a (fun _ => True) = legName P k true a (fun _ => False) := by
  apply last_congr (marks_inj v p S) (mark_ranks P S) _
  intro x _
  simp [prefixAt]

theorem prefix_end (x : Cross P S × Bool) (a : (visit x).1 = k.1) :
    prefixAt k true (fun _ => True) x ↔ (arcIndex x).2.val ≤ k.2.val := by
  have t : arcIndex x = k ↔ (arcIndex x).2.val = k.2.val :=
    ⟨fun e => by rw [e],fun e => Prod.ext ((arc_first x).trans a) (ZMod.val_injective _ e)⟩
  cases u : x.2 <;> simp [prefixAt,u,t,le_iff_lt_or_eq]

omit [NeZero N] in
theorem prefix_start (x : Cross P S × Bool) (k : Index N) :
    prefixAt k false (fun _ => False) x ↔ (arcIndex x).2.val < k.2.val := by
  simp [prefixAt]

theorem leg_next (v : 1 < N) (p : Generic P) (a : k.1 ∈ S) :
    legName P k true a (fun _ => True) =
      legName P (succ k) false (S:=S) a (fun _ => False) := by
  have c := marks_inj v p S
  have r := mark_ranks P S
  rcases succ_val v k with e|⟨e,h⟩
  · apply last_congr c r _
    intro x g
    simp only [Function.comp_apply,prefix_end _ (show (visit (readNames P S x)).1 = k.1 from g),
      prefix_start,e,Nat.lt_succ_iff]
  refine Eq.trans ?_ ((last_wrap c r a).trans ?_)
  · apply last_congr c r _
    intro x g
    change prefixAt _ _ _ (readNames P S x) ↔ True
    rw [prefix_end (readNames P S x) g]
    exact iff_true_intro (by have t := (arcIndex (readNames P S x)).2.val_lt;omega)
  apply last_congr c r _
  intro x _
  simp only [Function.comp_apply,prefix_start,e,Nat.not_lt_zero]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
