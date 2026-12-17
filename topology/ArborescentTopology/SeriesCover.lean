import ArborescentTopology.SphereExterior
import ArborescentTopology.TreeEquivalence
import ArborescentTopology.SeriesKnots

/-!
# The family as standard splices of two exteriors in the three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Laurent Examples Alexander

variable {x : Expr} {n : ℤ}

theorem bordered (x : Expr) : Bordered (piece x).cover.port := by
  induction x with
  | flat => exact solid_bordered
  | turn _ h => exact h.mark ⟨M.turn,⟨0,1⟩⟩ (by decide)
  | down _ h => exact h.mark ⟨M.twist 1,⟨0,0⟩⟩ (by decide)
  | back _ h => exact h.mark ⟨M.twist (-1),⟨0,0⟩⟩ (by decide)
  | sum _ _ h k => exact h.sum k

def splice (x y : Expr) := filling (piece x).cover (piece y).cover

theorem standard_splice (x y : Expr) :
    ClosedThree (splice x y).Space ∧ Graph.ClosedTree (splice x y).Space ∧
    ∃ r τ, BranchMap r τ ((draw x).close (draw y)) ∧ Standard τ ∧
      IsCoveringMap (((draw x).close (draw y))ᶜ.restrictPreimage r) ∧
      (∀ w : (splice x y).Space, r w ∈ (draw x).close (draw y) ↔ τ w = w) := by
  have j := (axial x).close (axial y)
  have e := (numerator_relative (expanded x) (expanded y)).transport Three.round
  obtain ⟨p,h,_⟩ := presented_cover (piece x).cover (piece y).cover e.symm
  let P : Presentation ((draw x).close (draw y)) := ⟨_,_,Screen.ambient_refl _⟩
  refine ⟨(bordered x).manifold (bordered y),Graph.tree_iff.mpr ⟨_,P,_,_,h,j⟩,
    p,_,h,j,h.complement,?_⟩
  exact h.fixed

theorem left_data (a : Good x n) :
    Primitive x.vec ∧ Profile (piece x).cover.port ⟨1,0⟩ ∧ HasCoefficient (piece x).X n ∧
    Nonempty (Realization (piece x).cover.port verticalChart) := by
  have p : Primitive x.vec := by rw [a.slope];exact ⟨1,0,rfl⟩
  have k := (profile p).1
  rw [a.slope] at k
  exact ⟨p,k,coefficient p a.index,vertical_exterior a⟩

theorem right_data :
    Primitive partner.vec ∧ Profile (piece partner).cover.port ⟨0,1⟩ ∧
    HasCoefficient (piece partner).X 1 ∧
    Nonempty (Realization (piece partner).cover.port horizontalChart) := by
  have p : Primitive partner.vec := by rw [end_data.2.2.1];exact ⟨0,1,rfl⟩
  have k := (profile p).1
  rw [end_data.2.2.1] at k
  have j := coefficient p end_data.2.2.2.1
  rw [Int.cast_one] at j
  exact ⟨p,k,j,horizontal_exterior⟩

theorem splice_data (a : Good x n) :
    Spliced (splice x partner) (piece x).cover (piece partner).cover ∧
    (∀ z, Subsingleton (First (splice x partner).Space z)) := by
  obtain ⟨p,m,_⟩ := left_data a
  obtain ⟨q,k,_⟩ := right_data
  have t := (profile p).2
  have j := (profile q).2
  exact ⟨Periods.splice m t k j _ (by decide) (plain_identification _ _) (.inl rfl),
    filling_unit m t k j (.inl rfl)⟩

theorem splice_tensor (a : Good x n) (ρ : Marks) :
    ∃ z, ∃ d : Assembly.Picture z, Trace ρ x partner d ∧ LMO.connected z = (n:ℚ) ∧
      curvature (polynomial (draw x) (draw partner)) = 288 * n ∧
      ∀ l r : ℚ, HasCoefficient (piece x).X l → HasCoefficient (piece partner).X r →
        LMO.Tensor.spliceL 0 0 l r = LMO.connected z := by
  obtain ⟨z,d,j,u,_,_⟩ := a.upper ρ
  have m := draw_represents x partner (single a.paired.1)
  have v := m.invariants.2.symm.trans a.paired.2
  refine ⟨z,d,j,u,by exact_mod_cast v,?_⟩
  intro l r e f
  have w : l = (n:ℚ) := by exact_mod_cast e.unique (left_data a).2.2.1
  have b : r = 1 := by exact_mod_cast f.unique right_data.2.2.1
  rw [w,b,(LMO.Tensor.splice _ _ _ _).1,u]
  ring

theorem inputs {n p : ℕ} (a : 0 < n) (b : p ≤ n) : Good (FamilyPoly.input n p) n := by
  have t := good (FamilyPoly.lastHand p) (FamilyPoly.hands n p)
  have l := FamilyPoly.count a b
  rw [show ((FamilyPoly.hands n p).length:ℤ)+1 = n by omega] at t
  exact t

/-- The cover of the very same embedded knot whose oriented state sum
is computed by `Series.family`. Both sides have explicit meridional
fillings in the three-sphere, and the two tensor computations agree. -/
theorem family_cover {n p : ℕ} (a : 0 < n) (b : p ≤ n) (ρ : Marks) :
    let x := FamilyPoly.input n p
    let P := splice x partner
    ClosedThree P.Space ∧ Graph.ClosedTree P.Space ∧
    (∀ w, Subsingleton (First P.Space w)) ∧
    (∃ (r : P.Space → RoundThree), ∃ τ, BranchMap r τ (Series.knot n p) ∧ Standard τ ∧
      IsCoveringMap ((Series.knot n p)ᶜ.restrictPreimage r)) ∧
    Spliced P (piece x).cover (piece partner).cover ∧
    Nonempty (Realization (piece x).cover.port verticalChart) ∧
    Nonempty (Realization (piece partner).cover.port horizontalChart) ∧
    HasCoefficient (piece x).X n ∧ HasCoefficient (piece partner).X 1 ∧
    ∃ z, ∃ d : Assembly.Picture z, Trace ρ x partner d ∧
      LMO.connected z = (n:ℚ) ∧ curvature (Series.poly n p) = 288 * n ∧
      ∀ l r : ℚ, HasCoefficient (piece x).X l → HasCoefficient (piece partner).X r →
        LMO.Tensor.spliceL 0 0 l r = LMO.connected z := by
  have t := inputs a b
  obtain ⟨m,g,r,τ,u,v,c,_⟩ := standard_splice (FamilyPoly.input n p) partner
  obtain ⟨s,h⟩ := splice_data t
  obtain ⟨_,_,j,e⟩ := left_data t
  obtain ⟨_,_,k,f⟩ := right_data
  obtain ⟨z,d,y,w,o,l⟩ := splice_tensor t ρ
  rw [Int.cast_natCast] at j w
  exact ⟨m,g,h,⟨r,τ,u,v,c⟩,s,e,f,j,k,z,d,y,w,o,l⟩

end Jones.Arborescent.Pillow.Geometry.Direct
