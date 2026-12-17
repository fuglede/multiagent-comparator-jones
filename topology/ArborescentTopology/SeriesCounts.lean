import ArborescentTopology.AnnularChoices

/-!
# Longitude counts for any number of summands of each handedness
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct Holonomy Periods Branched Raw Raw.Examples Patch
attribute [local instance] Branched.two_pos

open FamilyPoly (copies hands lastHand input)

def operations (b : Bool) : List Bool → Operator
  | [] => step (Extremal.handSign b)
  | c::cs => step (Extremal.handSign c) * operations b cs

theorem series_trace (b : Bool) (cs : List Bool) :
    TraceCounts (series b cs) false (operations b cs delta) := by
  induction cs with
  | nil => exact single_trace b false
  | cons c cs h => exact add_trace c (left_data (good b cs)).1 h

theorem replicate (b c : Bool) (cs : List Bool) (n) :
    operations b (copies n c ++ cs) = step (Extremal.handSign c) ^ n * operations b cs := by
  unfold copies
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,operations,ih,pow_succ',mul_assoc]

theorem hand_counts {n p : ℕ} (a : 0 < n) :
    operations (lastHand p) (hands n p) = step 1 ^ p * step (-1) ^ (n-p) := by
  by_cases k : p = 0
  · subst p
    have e := replicate true true [] (n-1)
    rw [List.append_nil,operations,← pow_succ, Nat.sub_add_cancel a] at e
    simpa [hands,lastHand,Extremal.handSign] using e
  have e := replicate false true [] (n-p)
  rw [List.append_nil,operations] at e
  rw [hands,lastHand,ite_eq_right k,ite_eq_right k,replicate,e]
  change step 1 ^ (p-1) * (step (-1) ^ (n-p) * step 1) = _
  rw [((step_commutes ..).pow_left (n-p)).eq,← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]

theorem input_trace {n p : ℕ} (a : 0 < n) :
    TraceCounts (input n p) false ((step 1 ^ p * step (-1) ^ (n-p)) delta) := by
  rw [← hand_counts a]
  exact series_trace _ _

end Jones.Arborescent.Pillow.Geometry.FiveLetter
