import ArborescentTopology.ShiftPolynomial

/-!
# The characteristic polynomial identity for a lifted seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

def characteristic {Y : Type} [TopologicalSpace Y] {c : Cochain Y ℤ}
    (h : Closed c) [Module.Finite ℚ (H1 (Sheet c))] : ℚ[X] :=
  (actionOne h 1).charpoly

theorem trivial_polynomial {Y : Type} [TopologicalSpace Y] {c : Cochain Y ℤ}
    (h : Closed c) [Module.Finite ℚ (H1 (Sheet c))] (t : Subsingleton (H1 (Sheet c))) :
    characteristic h = 1 := by
  have e : actionOne h 1 = 0 := LinearMap.ext fun _ => t.elim _ _
  rw [characteristic,e,LinearMap.charpoly_zero,Module.finrank_zero_of_subsingleton,pow_zero]

variable {L R Z : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace Z]
variable [CompactSpace L] [CompactSpace R] [CompactSpace Z] [T2Space L] [T2Space R]
variable (P : Ports Z L R) {c : Cochain P.Space ℤ} (h : Closed c)

variable [Module.Finite ℚ (H1 (Sheet c))]
    [Module.Finite ℚ (H1 (Sheet (pull c P.left)))]
    [Module.Finite ℚ (H1 (Sheet (pull c P.right)))]

theorem sewn_polynomial {v w m n : ℤ}
    (a : Indexing c v) (b : Indexing (pull c P.left) w)
    (d : Indexing (pull c P.right) m) (e : Indexing (pull (pull c P.left) P.l) n)
    (i : v ≠ 0) (j : w ≠ 0) (k : m ≠ 0) (l : n ≠ 0)
    (t : Subsingleton (H1 (Sheet (pull (pull c P.left) P.l)))) :
    (X^v.natAbs - 1) * (X^n.natAbs - 1) *
        (characteristic (h.pullback P.left_continuous) *
        characteristic (h.pullback P.right_continuous)) =
      (X^w.natAbs - 1) * (X^m.natAbs - 1) * characteristic h := by
  have := a.finite i
  have := b.finite j
  have := d.finite k
  have := e.finite l
  let Q := lifted P c
  have s := exact_polynomial Q.restrictZero Q.differenceZero Q.connect Q.restrictOne
    Q.restrict_injective Q.at_pieces_zero Q.at_seam_zero Q.at_total (Q.surjective t)
    _ _ _ _ _ (restrict_zero_move P h 1) (difference_zero_move P h 1)
    (connect_move P h 1) (restrict_one_move P h 1)
  rw [LinearMap.charpoly_prodMap,LinearMap.charpoly_prodMap,component_polynomial h a i,
    component_polynomial _ b j,component_polynomial _ d k,component_polynomial _ e l] at s
  exact s

omit [Module.Finite ℚ (H1 (Sheet (pull c P.right)))] in
theorem static_left (a : Function.Bijective (onOne (lifted P c).L.continuous)) :
    characteristic h = characteristic (h.pullback P.left_continuous) :=
  intertwines _ _ (LinearEquiv.ofBijective _ a)
    (fun u => congrArg Prod.fst (restrict_one_move P h 1 u))

omit [Module.Finite ℚ (H1 (Sheet (pull c P.left)))] in
theorem static_right (a : Function.Bijective (onOne (lifted P c).R.continuous)) :
    characteristic h = characteristic (h.pullback P.right_continuous) :=
  intertwines _ _ (LinearEquiv.ofBijective _ a)
    (fun u => congrArg Prod.snd (restrict_one_move P h 1 u))

end Jones.Arborescent.Pillow.Geometry.Alexander
