import ArborescentTopology.MeridianPropagation

/-!
# A primitive exponent cannot vanish on a meridian modulo any nontrivial modulus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]
variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {φ : Motion T →* G} {H : Subgroup G} {A : Set X}
    {c : Cochain X (Motion T)} {f : X → G} {K : Set RoundThree}

open Comparison
open Periods (PotentialAt)


def modulo (n : ℕ) (c : Cochain X (Motion T)) : Cochain X (ZMod n) :=
  fun x y => (c x y).power

def cyclic (n : ℕ) : Motion T →* Multiplicative (ZMod n) where
  toFun x := .ofAdd x.power
  map_mul' x y := by
    change ((x*y).power : ZMod n) = (x.power : ZMod n) + y.power
    rw [Motion.power_mul,Int.cast_add]
  map_one' := by
    change ((1 : Motion T).power : ZMod n) = 0
    rw [Motion.power_one,Int.cast_zero]

theorem Away.modulo (a : Away A c) (n : ℕ) : OffClosed A (modulo n c) := by
  intro x k
  obtain ⟨f,t⟩ := a x k
  refine ⟨fun z => ((f z).power : ZMod n),?_⟩
  filter_upwards [t] with y v
  filter_upwards [v] with z d
  rw [← d,Motion.power_mul,Int.cast_add,add_sub_cancel_right]
  rfl

theorem Spanning.primitive (s : Spanning A c) (k : Aᶜ.Nonempty) {n : ℕ} {a : X → ZMod n}
    (j : ∀ x ∈ Aᶜ, PotentialAt (modulo n c) a x) : n = 1 := by
  obtain ⟨x,l⟩ := k
  let f := Multiplicative.ofAdd ∘ a
  have v : Reduce A c (cyclic n) ⊥ f := by
    intro y b
    filter_upwards [j y b] with z d
    rw [Subgroup.mem_bot]
    change -a z + (modulo n c y z + a y) = 0
    rw [d,sub_add_cancel,neg_add_cancel]
  obtain ⟨g,u,t⟩ := (s _ _ _ v x l).2
  rw [base_mem,Subgroup.mem_bot] at u
  change -a x + (((g.power:ℤ) : ZMod n) + a x) = 0 at u
  rw [add_comm _ (a x),neg_add_cancel_left,t] at u
  have d := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp u)
  exact Nat.eq_one_of_dvd_one (by simpa using d)

theorem Spanning.nonzero {d : Cochain RoundThree (Motion T)}
    (s : Spanning K d) (a : Away K d) (q : Direct.AdmissibleCover K)
    (i : IsPreconnected K) {y : RoundThree} (k : y ∈ K) {n : ℕ}
    (b : RegularAt K (modulo n d) y) : n = 1 := by
  have w := (complement_connected q).nonempty
  obtain ⟨_,_,_,_,_,_,h,j,_⟩ := q
  obtain ⟨f,t⟩ := round_potential (a := modulo n d) (access h j) (complement_open h)
    (propagate j h (a.modulo n) i k b)
  exact s.primitive w t

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
