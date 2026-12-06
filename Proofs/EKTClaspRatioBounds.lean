import Proofs.EKTClaspTwistReconnection
import Proofs.RationalBilinearBounds

/-!
# Dyadic ratio ranges for crossing twists

A nonzero twist exponent of magnitude `k` gives the ratio
`(-1)^k * 2^(-4k)`. A tail of these ratios can be bounded by one
interval or split into its first point and the shorter tail.
-/

namespace Jones.EKT

open Lean.Grind RationalBilinear

/-- The smaller eigenvalue divided by the larger signed eigenvalue
for a twist exponent of magnitude `k`. -/
def twistRatio (k : Nat) : Rat := (-1 : Rat)^k * (2 : Rat)^(-4*(k : Int))

inductive TwistRatioRange where
  | point (value : Rat)
  | tail (first : Nat)

namespace TwistRatioRange

def Contains : TwistRatioRange → Rat → Prop
  | .point value, x => x = value
  | .tail first, x => ∃ k : Nat, first ≤ k ∧ x = twistRatio k

def interval : TwistRatioRange → Interval
  | .point value => ⟨value,value⟩
  | .tail first => ⟨-((2 : Rat)^(-4*(first : Int))), (2 : Rat)^(-4*(first : Int))⟩

theorem inside {range : TwistRatioRange} {x : Rat} (h : range.Contains x) :
    range.interval.lower ≤ x ∧ x ≤ range.interval.upper := by
  cases range with
  | point value =>
    change x = value at h
    subst x
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | tail first =>
    obtain ⟨k,le,rfl⟩ := h
    have bound := two_zpow_mono (show -4*(k : Int) ≤ -4*(first : Int) by omega)
    have pos : 0 < (2 : Rat)^(-4*(k : Int)) := Rat.zpow_pos (by decide)
    change -((2 : Rat)^(-4*(first : Int))) ≤ twistRatio k ∧ twistRatio k ≤ (2 : Rat)^(-4*(first : Int))
    rw [twistRatio, negOne_pow]
    split <;> grind

theorem split_tail {first : Nat} {x : Rat} (h : (tail first).Contains x) :
    (point (twistRatio first)).Contains x ∨ (tail (first+1)).Contains x := by
  obtain ⟨k,le,eq⟩ := h
  by_cases same : k = first
  · subst k
    exact .inl eq
  · exact .inr ⟨k,by omega,eq⟩

private def splitLeft (first : Nat) (y : TwistRatioRange) : List (TwistRatioRange × TwistRatioRange) :=
  [(.point (twistRatio first),y),(.tail (first+1),y)]

private def splitRight (x : TwistRatioRange) (first : Nat) : List (TwistRatioRange × TwistRatioRange) :=
  [(x,.point (twistRatio first)),(x,.tail (first+1))]

private def subdivide : TwistRatioRange → TwistRatioRange → List (TwistRatioRange × TwistRatioRange)
  | .point _, .point _ => []
  | .point a, .tail first => splitRight (.point a) first
  | .tail first, .point b => splitLeft first (.point b)
  | .tail first, .tail second =>
    if first ≤ second then splitLeft first (.tail second) else splitRight (.tail first) second

private theorem subdivide_covers {x y : TwistRatioRange} {a b : Rat} (ha : x.Contains a) (hb : y.Contains b)
    (nonempty : (subdivide x y).isEmpty = false) :
    ∃ pair ∈ subdivide x y, pair.1.Contains a ∧ pair.2.Contains b := by
  have onLeft {first : Nat} {y : TwistRatioRange} (ha : (tail first).Contains a) (hb : y.Contains b) :
      ∃ pair ∈ splitLeft first y, pair.1.Contains a ∧ pair.2.Contains b := by
    rcases split_tail ha with h | h
    · exact ⟨(.point (twistRatio first),y),by simp [splitLeft],h,hb⟩
    · exact ⟨(.tail (first+1),y),by simp [splitLeft],h,hb⟩
  have onRight {x : TwistRatioRange} {first : Nat} (ha : x.Contains a) (hb : (tail first).Contains b) :
      ∃ pair ∈ splitRight x first, pair.1.Contains a ∧ pair.2.Contains b := by
    rcases split_tail hb with h | h
    · exact ⟨(x,.point (twistRatio first)),by simp [splitRight],ha,h⟩
    · exact ⟨(x,.tail (first+1)),by simp [splitRight],ha,h⟩
  cases x <;> cases y
  · simp [subdivide] at nonempty
  · exact onRight ha hb
  · exact onLeft ha hb
  · simp only [subdivide]
    split
    · exact onLeft ha hb
    · exact onRight ha hb

/-- Check the whole rectangle first, subdividing the slower-decaying
tail only when the coarser rectangle fails. -/
def check (p : Coefficients) : Nat → TwistRatioRange → TwistRatioRange → Bool
  | 0, x, y => checkRectangle p x.interval y.interval
  | fuel+1, x, y => checkRectangle p x.interval y.interval ||
    let parts := subdivide x y
    !parts.isEmpty && parts.all (fun (u,v) => check p fuel u v)

theorem check_sound (p : Coefficients) (fuel : Nat) (x y : TwistRatioRange) (a b : Rat)
    (ha : x.Contains a) (hb : y.Contains b) (checked : check p fuel x y = true) :
    ∃ k : Int, (2 : Rat)^k < p.value a b ∧ p.value a b < (2 : Rat)^(k+1) ∨
      (2 : Rat)^k < -p.value a b ∧ -p.value a b < (2 : Rat)^(k+1) := by
  induction fuel generalizing x y with
  | zero => exact checkRectangle_sound p x.interval y.interval a b (inside ha) (inside hb) checked
  | succ fuel ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at checked
    rcases checked with coarse | ⟨nonempty,covered⟩
    · exact checkRectangle_sound p x.interval y.interval a b (inside ha) (inside hb) coarse
    · have h : (subdivide x y).isEmpty = false := by
        cases h : (subdivide x y).isEmpty <;> simp_all
      obtain ⟨⟨u,v⟩,member,hu,hv⟩ := subdivide_covers ha hb h
      exact ih u v hu hv (List.all_eq_true.mp covered (u,v) member)

end TwistRatioRange
end Jones.EKT
