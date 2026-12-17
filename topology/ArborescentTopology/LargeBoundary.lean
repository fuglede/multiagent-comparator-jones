import ArborescentTopology.SeamCriterion

/-!
# Large denominators and incompressible tori both meet the seam criterion
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods (Profile)
variable {X : Type} [TopologicalSpace X] {A : Set Ball} {C : TangleCover X A} {x : V}

theorem large_independent (p : Profile C.port x) (h : 2 ≤ x.q.natAbs) (i : Bool) :
    Independent (across C i) (around C i) := by
  obtain ⟨f,u,v⟩ := exterior_winding p C.embedding.continuous i
  change f (Periods.classOf (across C i)) = -x.p at u
  change f (Periods.classOf (around C i)) = x.q at v
  constructor
  · intro k e
    have d := congrArg (fun z => f (Periods.classOf z)) e
    simp only [class_zpow,map_zsmul,v,class_one,map_zero,zsmul_eq_mul,Int.cast_id] at d
    exact (mul_eq_zero.mp d).resolve_right (by omega)
  intro k e
  have d := congrArg (fun z => f (Periods.classOf z)) e
  simp only [u,class_zpow,map_zsmul,v,zsmul_eq_mul,Int.cast_id] at d
  obtain ⟨l,m,t⟩ := p.primitive
  have a : x.q * (l - m*k) = 1 := by grind
  have := Int.eq_one_or_neg_one_of_mul_eq_one a
  omega

theorem injective_independent (p : Injects C.embedding.continuous) (i : Bool) :
    Independent (across C i) (around C i) := by
  have t {k l : ℤ} (e : across C i ^ k * around C i ^ l = 1) : k = 0 ∧ l = 0 := by
    have u : portMap C i (horizontal i ^ k * vertical i ^ l) = portMap C i 1 := by
      rw [map_mul,map_zpow,map_zpow,map_one]
      exact e
    exact torus_free i (p _ u)
  constructor
  · intro k e
    exact (t (k := 0) (l := k) (by rw [zpow_zero,e,one_mul])).2
  intro k e
  have z := (t (k := 1) (l := -k) (by rw [zpow_one,zpow_neg,e,mul_inv_cancel])).1
  exact one_ne_zero z

end Jones.Arborescent.Pillow.Geometry.Holonomy
