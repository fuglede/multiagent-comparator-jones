import ArborescentTopology.FiniteTrace

/-!
# Perfectness of all groups with the binary triangle generators
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Five

theorem Binary.perfect {A G : Type} [Group G] [CommGroup A] {a b : G}
    (h : Binary a b) (f : G →* A) (g : G) : f g = 1 := by
  have j := congrArg f (h.1.trans h.2.1.symm)
  rw [map_pow,map_pow,map_mul,mul_pow,show f a ^ 3 = f a ^ 2 * f a from pow_succ _ 2] at j
  have k := mul_left_cancel j
  have p := congrArg f h.1
  rw [map_pow,map_pow,k,← pow_mul] at p
  have y : f b = 1 := mul_left_cancel (a := (f b)^5) (by rw [mul_one,← pow_succ];exact p)
  exact h.2.2 f.ker (by rw [MonoidHom.mem_ker,k,y,one_pow]) (by rwa [MonoidHom.mem_ker]) g

theorem five_perfect {G : Type} [Group G] (f : G ≃* Group5) :
    Subsingleton (Group.Abelianization G) := by
  have i (u : Group.Abelianization G) : u = 1 := by
    obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ u
    have t := binary.perfect (Group.Abelianization.of.comp f.symm.toMonoidHom) (f g)
    simpa using t
  exact ⟨fun a b => (i a).trans (i b).symm⟩

theorem finite_at_base {W : Type} [TopologicalSpace W] [PathConnectedSpace W] {x : W}
    (h : Finite (FundamentalGroup W x)) : FiniteLoops W := by
  intro y
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  exact Finite.of_injective _ e.injective

end Jones.Arborescent.Pillow.Geometry.Holonomy
