import Proofs.BarNatanDifferential
import Proofs.BarNatanReidemeisterThreeCodes

/-! The idempotent coefficients for all twelve local cube edges. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube
open Classical ResolutionComponents
open BarNatanColoring (coloring_iff_rows free)
open BarNatan (differential downFlag setState setState_color setState_bits_at setState_bits_other)
open Linearization (sum_congr sum_delta)
open Pivot (basis)
open ReidemeisterThreeSmoothing (Arrow Side color_agreement circleSideColor placeVertex liftBoundary)

def arrowIndex {m : Nat} : Arrow → Fin (m+3)
  | .noneFirst | .middleFirstMiddle | .lastOuter | .middleLastAll => 0
  | .noneMiddle | .firstFirstMiddle | .lastMiddleLast | .outerAll => 1
  | .noneLast | .firstOuter | .middleMiddleLast | .firstMiddleAll => 2

theorem edge_bits {m : Nat} (a : Arrow) (tail : Fin m → Bool) :
    withPrefix a.source tail (arrowIndex a) = false ∧ withPrefix a.target tail (arrowIndex a) = true := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem edge_other {m : Nat} (a : Arrow) (tail : Fin m → Bool) (k : Fin (m+3))
    (other : k ≠ arrowIndex a) : withPrefix a.source tail k = withPrefix a.target tail k := by
  revert other
  refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun v => Fin.cases ?_ (fun _ => ?_) v) u) k
  · intro ne
    cases a <;> first | rfl | exact False.elim (ne rfl)
  · intro ne
    cases a <;> first | rfl | exact False.elim (ne rfl)
  · intro ne
    cases a <;> first | rfl | exact False.elim (ne rfl)
  · intro _
    simp

/-- If the indicated bit differs, it is the only term that can
contribute to this matrix entry. -/
theorem entry_at_of_bits {n : Nat} {w : BraidWord n} [DecidableEq (State w)] {u v : State w}
    (i : Fin w.length) (source : u.bits i = false) (target : v.bits i = true) :
    differential (basis u) v = (downFlag v i && basis u (setState v i false)) := by
  let f (k : Fin w.length) := downFlag v k && basis u (setState v k false)
  change Linearization.sum (List.finRange w.length) f = f i
  rw [← sum_delta (List.finRange w.length) (List.nodup_finRange _) i (List.mem_finRange i) f]
  apply sum_congr
  intro k _
  by_cases same : k = i
  · subst k
    simp
  · have diff : u ≠ setState v k false := by
      intro eq
      have bit := congrArg (fun (t : State w) => t.bits i) eq
      rw [source, setState_bits_other _ _ (Ne.symm same), target] at bit
      contradiction
    simp [f, basis, diff]

private theorem entry_iff_color {n : Nat} {w : BraidWord n} {u v : State w} (i : Fin w.length)
    (source : u.bits i = false) (target : v.bits i = true)
    (rest : ∀ k, k ≠ i → u.bits k = v.bits k) :
    differential (basis u) v = true ↔ u.color = v.color := by
  rw [entry_at_of_bits i source target]
  constructor
  · intro nz
    have same := of_decide_eq_true (Bool.and_eq_true_iff.mp nz).2
    exact (congrArg State.color same).trans (setState_color _ _ _)
  · intro same
    have acceptsU := ((coloring_iff_rows _ _ _).mp u.colored).2 i
    have acceptsV := ((coloring_iff_rows _ _ _).mp v.colored).2 i
    rw [source, same] at acceptsU
    rw [target] at acceptsV
    have allowed : free w v.color i = true := by simp [free, acceptsU, acceptsV]
    have state : u = setState v i false := by
      apply State.ext_by_bits_color _ (same.trans (setState_color _ _ _).symm)
      funext k
      by_cases eq : k = i
      · subst k
        rw [source, setState_bits_at _ _ _ allowed]
      · rw [rest k eq, setState_bits_other _ _ eq]
    simp [downFlag, target, allowed, basis, state]

/-- Every local idempotent coefficient is the exterior color test and,
for the three edges involving the interior circle, the incident color test. -/
theorem local_entry {n : Nat} (i j : Fin n) (adjacent : i.val+1 = j.val) (side : Side)
    (w : BraidWord n) (a : Arrow) (tail : Fin w.length → Bool)
    {u v : State (word i j side w)} (source : u.bits = withPrefix a.source tail)
    (target : v.bits = withPrefix a.target tail) :
    differential (basis u) v = true ↔
      (∀ x ∈ closedVertices n (3+w.length), x.1 = 0 ∨ 3 ≤ x.1 → u.color x = v.color x) ∧
        (∀ p ∈ (a.tie side).toList,
          circleSideColor side a (u.color ∘ placeVertex i) (v.color ∘ placeVertex i) =
            u.color (placeVertex i (liftBoundary p))) := by
  rw [entry_iff_color (arrowIndex a) (by rw [source]; exact (edge_bits a tail).1)
    (by rw [target]; exact (edge_bits a tail).2) (fun k ne => by rw [source,target]; exact edge_other a tail k ne)]
  have cu := u.colored
  have cv := v.colored
  rw [source, rows_prefix] at cu
  rw [target, rows_prefix] at cv
  have colors := color_agreement i j adjacent side a (rows w tail) cu cv
  have len : (rows w tail).length = w.length := by simp [rows]
  rw [len] at colors
  rw [← colors]
  constructor
  · intro eq x _
    exact congrFun eq x
  · intro agrees
    funext x
    by_cases hx : x ∈ closedVertices n (3+w.length)
    · exact agrees x hx
    · have outside : x ∉ closedVertices n (word i j side w).length := by
        have length : (word i j side w).length = 3+w.length := by
          change w.length+3 = 3+w.length
          omega
        rwa [length]
      rw [u.padding x outside, v.padding x outside]

end Jones.Khovanov.BarNatanReidemeisterThree
