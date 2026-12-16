import ArborescentTopology.UnknotCover

/-!
# The covering three-manifold at tensor level zero
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Raw.Laurent
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {K : Set RoundThree} {τ : X → X} {r : X → RoundThree}

theorem sphere_of_unknot (h : BranchMap r τ K) (a : Standard τ) (u : Unknotted K) :
    Nonempty (X ≃ₜ RoundThree) := by
  obtain ⟨H,_,m⟩ := u
  obtain ⟨e,_⟩ := lift_pair h ProductSphere.cover a ProductSphere.standard (H.atTime 1) m
  exact ⟨e.trans ProductSphere.toRound⟩

theorem sphere_of_one (P : Diagram.Presentation K) (k : IsConnected K)
    (u : ∀ n : ℤ, coeff P.coefficients n = if n = 0 then 1 else 0)
    (h : BranchMap r τ K) (a : Standard τ) :
    Nonempty (X ≃ₜ RoundThree) :=
  sphere_of_unknot h a (P.detects k u)

theorem trivial_of_zero (P : Diagram.Presentation K)
    {ρ : Raw.Marks} {z : Tree.Presentation} {p : Assembly.Picture z}
    (j : Raw.Trace ρ P.left.raw P.right.raw p) (e : LMO.connected z = 0) : Unknotted K := by
  rw [LMO.connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid] at e
  have v : z.score.level = 0 := Rat.intCast_inj.mp (e.trans
    (show (0:Rat) = ((0:ℤ):Rat) by decide +kernel))
  have b := (Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.1.mp v
  obtain ⟨A,i,l⟩ := P.left.placed
  obtain ⟨B,k,r⟩ := P.right.placed
  exact P.realizes.trans (((numerator_relative l r).symm.transport Three.round).trans
    (circle_sound (Raw.Moves.from_trace j b) A B i k))

theorem sphere_of_zero (P : Diagram.Presentation K)
    {ρ : Raw.Marks} {z : Tree.Presentation} {p : Assembly.Picture z}
    (j : Raw.Trace ρ P.left.raw P.right.raw p) (e : LMO.connected z = 0)
    (h : BranchMap r τ K) (a : Standard τ) :
    Nonempty (X ≃ₜ RoundThree) :=
  sphere_of_unknot h a (trivial_of_zero P j e)

theorem zero_cover (P : Diagram.Presentation K) {ρ : Raw.Marks}
    {z : Tree.Presentation} {p : Assembly.Picture z}
    (j : Raw.Trace ρ P.left.raw P.right.raw p) (e : LMO.connected z = 0) :
    Nonempty ((Branched.closure P).Space ≃ₜ RoundThree) := by
  obtain ⟨_,_,_,h,_,a⟩ := standard_cover P
  exact sphere_of_zero P j e h a

end Jones.Arborescent.Pillow.Geometry.Comparison
