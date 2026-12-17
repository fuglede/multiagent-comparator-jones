import ArborescentTopology.TrailGap

/-!
# Regularize all gaps in one turn, retaining the already regular arcs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

variable {q : Angle}

open Sampling Sampling.Cabling Sampling.Cabling.Collar

theorem sweep (p : Based F m o q) (j : phase a ∈ anchors m q) (k : phase b ∈ anchors m q)
    (r : a < b) (y : b ≤ a+2) (S : Finset ℝ)
    (s : ∀ t ∈ Ioo a b, phase t ∈ anchors m q → t ∈ S) :
    Sweep F m o q a b := by
  induction S using Finset.induction_on generalizing F a b with
  | empty => exact gap p j k r y (by simpa using s)
  | @insert u S _ ih =>
    by_cases h : u ∈ Ioo a b ∧ phase u ∈ anchors m q
    · have l := h.1.1
      have m := h.1.2
      obtain ⟨G,f,c⟩ := ih p j h.2 l (by linarith) (fun t v g =>
        (Finset.mem_insert.mp (s t ⟨v.1,v.2.trans m⟩ g)).resolve_left v.2.ne)
      obtain ⟨H,d,e⟩ := ih f.based h.2 k m (by linarith) (fun t v g =>
        (Finset.mem_insert.mp (s t ⟨l.trans v.1,v.2⟩ g)).resolve_left v.1.ne')
      refine ⟨H,f.trans d,fun t v => ?_⟩
      rcases le_total t u with a|a
      · exact d.retain _ (c t ⟨v.1,a⟩)
      exact e t ⟨a,v.2⟩
    refine ih p j k r y (fun t i e => (Finset.mem_insert.mp (s t i e)).resolve_left ?_)
    rintro rfl
    exact h ⟨i,e⟩

theorem circuit (p : Based F m o q) :
    ∃ G, Based G m o q ∧ Ambient (knot F) (knot G) ∧ Moving (front G) := by
  obtain ⟨a,rfl⟩ := phase_quotient.surjective q
  let L (z : Angle) := ((AddCircle.equivIco (2:ℝ) a) z).val
  have v : (L '' anchors m (phase a)).Finite := ((finite_range m).insert _).image _
  have g : phase (a+2) = phase a := phase_iff.mpr ⟨1,by ring⟩
  have l : phase a ∈ anchors m (phase a) := mem_insert _ _
  have h (t) (k : t ∈ Ioo a (a+2)) (b : phase t ∈ anchors m (phase a)) : t ∈ v.toFinset := by
    refine v.mem_toFinset.mpr ⟨_,b,?_⟩
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p:=(2:ℝ)) ⟨k.1.le,k.2⟩)
  obtain ⟨G,w,j⟩ := sweep p l (by rw [g];exact l) (by linarith) le_rfl _ h
  refine ⟨G,w.based,w.ambient,fun z => ?_⟩
  have e := j (L z) (Ico_subset_Icc_self ((AddCircle.equivIco (2:ℝ) a z).prop))
  rw [show phase (L z) = z from AddCircle.coe_equivIco] at e
  exact e.speed

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
