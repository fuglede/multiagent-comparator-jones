import ArborescentTopology.SumSeifert

/-!
# Independent relations indexed by the Seifert circles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

variable {B : PlanarData π R} {c : Fin n → Bool}

namespace Coloring

/-- The incidence map of the Seifert graph. -/
def incidence (π : Equiv.Perm (Visit n)) :
    (SeifertCycle π → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x i := x (circleOf π (i,false)) - x (circleOf π (i,true))
  map_add' x y := by ext i;simp only [Pi.add_apply];ring
  map_smul' t f := by ext i;simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]

theorem constant (B : PlanarData π R) {X : Type} (f : Visit n → X)
    (a : ∀ i b, f (π.symm (i,b)) = f (i,b)) (v w) : f v = f w := by
  let S := {u | f v = f u}
  have t : S = Set.univ := by
    refine B.circuit S ⟨v,rfl⟩ (fun u h => ?_)
    have d := a (π u).1 (π u).2
    rw [Prod.mk.eta,π.symm_apply_apply] at d
    exact Eq.trans h d
  exact show w ∈ S by rw [t];trivial

theorem kernel (B : PlanarData π R) (r : LinearMap.ker (incidence π)) (x y : SeifertCycle π) :
    r.val x = r.val y := by
  obtain ⟨v,rfl⟩ := circle_onto π x
  obtain ⟨w,rfl⟩ := circle_onto π y
  apply constant B (r.val ∘ circleOf π) _ v w
  intro i b
  simp only [Function.comp_apply,circle_end]
  have k : r.val (circleOf π (i,false)) - r.val (circleOf π (i,true)) = 0 :=
    congrFun (LinearMap.mem_ker.mp r.prop) i
  cases b
  · exact (sub_eq_zero.mp k).symm
  exact sub_eq_zero.mp k

theorem incidence_rank (B : PlanarData π R) (z : 0 < n) :
    seifertCount π ≤ finrank ℚ (LinearMap.range (incidence π)) + 1 := by
  let x := circleOf π (⟨0,z⟩,false)
  let f : LinearMap.ker (incidence π) →ₗ[ℚ] ℚ :=
    (LinearMap.proj x).comp (LinearMap.ker (incidence π)).subtype
  have t (r : LinearMap.ker (incidence π)) (y) : r.val y = f r := kernel B r y x
  have u : Function.Injective f := by
    intro r s h
    exact Subtype.ext (funext fun y => (t r y).trans (h.trans (t s y).symm))
  let := Fintype.ofFinite (SeifertCycle π)
  have l := LinearMap.finrank_le_finrank_of_injective u
  have d := (incidence π).finrank_range_add_finrank_ker
  rw [finrank_self] at l
  rw [finrank_pi,← Nat.card_eq_fintype_card] at d
  unfold seifertCount
  omega

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
