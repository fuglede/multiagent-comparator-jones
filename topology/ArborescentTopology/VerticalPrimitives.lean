import ArborescentTopology.VerticalCone

/-!
# Flat transports on a knot complement admit primitives on both visible sets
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

/-- Only the germs at points of the knot complement are used. -/
def FlatOff (K : Set RoundThree) (c : Cochain RoundThree G) : Prop :=
  ∀ x ∉ K, ∃ f, ∀ᶠ y in 𝓝 x, PrimitiveAt c f y

def Reduces (K : Set RoundThree) (c : Cochain RoundThree G) (H : Subgroup G) : Prop :=
  ∃ f : RoundThree → G, ∀ x ∉ K, ∀ᶠ y in 𝓝 x, (f y)⁻¹ * (c x y * f x) ∈ H

theorem FlatOff.pullback (h : FlatOff K c) {X : Type} [TopologicalSpace X]
    {f : X → RoundThree} (d : Continuous f) (j : ∀ x, f x ∉ K) : Flat (pull c f) := by
  intro x
  obtain ⟨g,t⟩ := h _ (j x)
  exact ⟨g ∘ f,(d.continuousAt.eventually t).mono (fun y a => a.pullback d.continuousAt rfl)⟩

theorem pole (K : Set RoundThree) [Nonempty K] (i : Bool) :
    ∃ p : visible K i, ∀ y : visible K i, contract i (0,y) = p.val := by
  let x : Four := (((0,0),sign i),0)
  have a : clear K i x := by
    intro y _
    cases i <;> norm_num [x,sign,dropHeight,gauge]
  refine ⟨⟨euclidean.normalize x a.ne,a.scale (inv_pos.mpr (euclidean.positive _ a.ne))⟩,fun y => ?_⟩
  apply Subtype.ext
  change dilate (euclidean.length (slide i 0 y.val.val))⁻¹ (slide i 0 y.val.val) =
    dilate (euclidean.length x)⁻¹ x
  rw [show slide i 0 y.val.val = x by simp [x,slide]]

theorem FlatOff.primitive [Nonempty K] [CompactSpace K] (h : FlatOff K c) (P : Projection K n)
    (i : Bool) : ∃ f, ∀ x ∈ visible K i, PrimitiveAt c f x := by
  obtain ⟨p,d⟩ := pole K i
  let U := visible K i
  let j : U → RoundThree := Subtype.val
  let F : C(I × U,U) := ⟨fun z => ⟨contract i z,contract_in i z⟩,
    (contract_cont i).subtype_mk _⟩
  have t := h.pullback (show Continuous j from continuous_subtype_val)
    (fun x => outside i P x.prop)
  obtain ⟨g,v⟩ := t.contract F p (fun y => Subtype.ext (d y))
  have b : (fun y => F (1,y)) = id := funext fun y => Subtype.ext (contract_one i y)
  rw [b] at v
  let f := Function.extend j g (fun _ => 1)
  have r (x) : f (j x) = g x := (show Function.Injective j from Subtype.val_injective).extend_apply _ _ _
  refine ⟨f,fun x k => ?_⟩
  let y : U := ⟨x,k⟩
  change ∀ᶠ z in 𝓝 (j y), c (j y) z * f (j y) = f z
  have a : IsOpenEmbedding j := (visible_open i P).isOpenEmbedding_subtypeVal
  rw [← a.map_nhds_eq,eventually_map]
  filter_upwards [v y] with z l
  rw [r,r]
  exact l

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
