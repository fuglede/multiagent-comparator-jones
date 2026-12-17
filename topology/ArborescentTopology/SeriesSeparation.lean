import ArborescentTopology.SpliceChoices

/-!
# Distinct branched cover groups and distinct knots for each hand count
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct Holonomy Periods Branched Raw Raw.Examples Patch
attribute [local instance] Branched.two_pos

open Charts Three Diagram
open FamilyPoly (input)

variable {n p q : ℕ}

theorem count_family (a : 0 < n) (b : p ≤ n) :
    let U := (piece (input n p)).cover
    let V := (piece partner).cover
    (Nat.card (AtFilling U V →* A5):ℤ) = 1 + scale * tally n p := by
  let U := (piece (input n p)).cover
  let V := (piece partner).cover
  have t := (profile (left_data (inputs a b)).1).2
  have v := (profile right_data.1).2
  have e := filling_choices t v U V A5
  obtain ⟨_,_,k⟩ := partner_basis
  obtain ⟨h,c⟩ := input_trace (p := p) a
  change (Nat.card (AtFilling U V →* A5):ℤ) = _
  rw [Nat.card_congr e]
  exact splice_count k h c

theorem same_count {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (G →* A5) = Nat.card (H →* A5) :=
  Nat.card_congr ⟨fun f => f.comp e.symm.toMonoidHom,fun g => g.comp e.toMonoidHom,
    fun f => MonoidHom.ext fun x => by simp,fun g => MonoidHom.ext fun x => by simp⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {r : X → RoundThree} {τ : X → X}
    {s : Y → RoundThree} {ρ : Y → Y}

theorem cover_count (a : 0 < n) (b : p ≤ n) (d : BranchMap r τ (Series.knot n p)) (j : Standard τ)
    (x : X) : (Nat.card (FundamentalGroup X x →* A5):ℤ) = 1 + scale * tally n p := by
  obtain ⟨m,_,_,_,h,k,_⟩ := standard_splice (input n p) partner
  obtain ⟨e,_⟩ := Comparison.unique d h j k
  obtain ⟨f⟩ := Alexander.loop_equivalence e x
  have := m.paths
  let P := Direct.splice (input n p) partner
  rw [same_count (f.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ (P.left
    (P.l (Holonomy.side false start)))))]
  exact count_family a b

theorem group_separation (a : 0 < n) (b : p ≤ n) (c : q ≤ n)
    (d : BranchMap r τ (Series.knot n p)) (j : Standard τ)
    (t : BranchMap s ρ (Series.knot n q)) (k : Standard ρ)
    {x : X} {y : Y} (e : FundamentalGroup X x ≃* FundamentalGroup Y y) : p = q := by
  have h := cover_count a b d j x
  rw [same_count e,cover_count a c t k y] at h
  exact tally_inj b c (mul_left_cancel₀ scale_pos.ne' (add_left_cancel h.symm))

theorem cover_separation (a : 0 < n) (b : p ≤ n) (c : q ≤ n)
    (d : BranchMap r τ (Series.knot n p)) (j : Standard τ)
    (t : BranchMap s ρ (Series.knot n q)) (k : Standard ρ) (e : X ≃ₜ Y) : p = q := by
  obtain ⟨x⟩ := (family_manifold a b d j).1.paths.nonempty
  exact group_separation a b c d j t k (Alexander.loop_equivalence e x).some

theorem knot_separation (a : 0 < n) (b : p ≤ n) (c : q ≤ n)
    (h : Weave.Pairs (Series.knot n p) (Series.knot n q)) : p = q := by
  obtain ⟨f,g⟩ := h
  obtain ⟨_,_,_,_,d,j,_⟩ := standard_splice (input n p) partner
  obtain ⟨_,_,_,_,t,k,_⟩ := standard_splice (input n q) partner
  obtain ⟨e,_⟩ := Comparison.lift_pair d t j k f g
  exact cover_separation a b c d j t k e

theorem distinct_knots (a : 0 < n) :
    Pairwise fun p q : Fin (n+1) => ¬Ambient (Series.knot n p) (Series.knot n q) :=
  fun _ _ h t => h (Fin.ext (knot_separation a (by omega) (by omega) (Weave.Pairs.ambient t)))

end Jones.Arborescent.Pillow.Geometry.FiveLetter
