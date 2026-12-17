import ArborescentTopology.VerticalPrimitives

/-!
# The only hidden points of the knot complement are between crossing strands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {G : Type} [Group G] {c : Cochain RoundThree G}
variable {P : Projection K n}

open Winding
variable {x : RoundThree} {p : Boundary} {t : ℝ}

theorem positive_hidden (h : ∀ i, x ∉ visible K i) : 0 < raySize x := by
  by_contra v
  have b := le_antisymm (not_lt.mp v) (show 0 ≤ raySize x from gauge_nonneg _)
  have f : x.val.1.2 ≠ 0 := by
    intro w
    have d := gauge_zero b
    apply Measure.nonzero x
    have a := congrArg Prod.fst d
    have b := congrArg Prod.snd d
    exact Prod.ext (Prod.ext a w) b
  have u : ∃ i, 0 < sign i * x.val.1.2 := by
    rcases lt_or_gt_of_ne f with l|l
    · exact ⟨false,by simp [sign,l]⟩
    exact ⟨true,by simp [sign,l]⟩
  obtain ⟨i,k⟩ := u
  apply h i
  intro y _
  change 0 < sign i * (x.val.1.2 - raySize x * _)
  rwa [b,zero_mul,sub_zero]

theorem clear_top (P : Projection K n) :
    atHeight p t ∈ visible K true ↔ ∀ y : K, P.project y = p → altitude y.val < t := by
  simp [clear_iff true P,sign,sub_pos]

theorem clear_bot (P : Projection K n) :
    atHeight p t ∈ visible K false ↔ ∀ y : K, P.project y = p → t < altitude y.val := by
  simp [clear_iff false P,sign]

theorem between (P : Projection K n) (D : Crossings K n) (m : x ∉ K)
    (h : ∀ i, x ∉ visible K i) :
    ∃ (i : Fin n) (t : ℝ), x = atHeight (P.project (D.hi i)) t ∧
      altitude (D.lo i).val < t ∧ t < altitude (D.hi i).val := by
  obtain ⟨p,_,u⟩ := coordinates (positive_hidden h)
  let t := altitude x
  have d (y : K) (j : P.project y = p) : altitude y.val ≠ t := by
    intro v
    have k := recover (P.poles _ y.prop) (P.project_view y)
    rw [j,v,u] at k
    exact m (k.symm ▸ y.prop)
  have a : atHeight p t ∉ visible K true := fun w => h _ (u ▸ w)
  have b : atHeight p t ∉ visible K false := fun w => h _ (u ▸ w)
  rw [clear_top P] at a
  rw [clear_bot P] at b
  push Not at a b
  obtain ⟨y,r,k⟩ := a
  obtain ⟨z,s,l⟩ := b
  have j := k.lt_of_ne (d y r).symm
  have g := l.lt_of_ne (d z s)
  rcases D.pair y z (P.project_eq.mp (r.trans s.symm)) with rfl|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (lt_asymm j g).elim
  · exact ⟨i,t,by rw [r];exact u.symm,g,j⟩
  exact ((D.above i).not_ge (g.trans j).le).elim

theorem overlap [Nonempty K] (P : Projection K n)
    (a : x ∈ visible K true) (b : x ∈ visible K false) :
    ∃ p, p ∉ P.shadow ∧ ∃ t, x = atHeight p t := by
  have k : 0 < raySize x := by
    by_contra h
    have z := le_antisymm (not_lt.mp h) (show 0 ≤ raySize x from gauge_nonneg _)
    obtain ⟨y⟩ := ‹Nonempty K›
    have u : dropHeight x.val = times (raySize x) (view y.val) := by
      rw [gauge_zero z,z];simp [times];rfl
    have d := a y u
    have f := b y u
    change gauge (dropHeight x.val) = 0 at z
    simp [z,sign] at d f
    linarith
  obtain ⟨p,_,u⟩ := coordinates k
  refine ⟨p,?_,_,u.symm⟩
  rintro ⟨y,rfl⟩
  exact lt_asymm ((clear_top P).mp (u.symm ▸ a) y rfl)
    ((clear_bot P).mp (u.symm ▸ b) y rfl)

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
