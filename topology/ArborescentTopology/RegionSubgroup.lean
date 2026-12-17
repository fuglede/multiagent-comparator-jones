import ArborescentTopology.AllLabels

/-!
# The region quotients suffice to reduce all transport in the complement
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

open Winding LocalCrossing Patch
variable {H : Subgroup G} (A : Labels K c)

theorem Labels.reduces (h : FlatOff K c) (P : Projection K n) (e : Angle ≃ₜ K)
    (k : A.Agree H) : Reduces K c H := by
  classical
  have b (x) : ∃ f, x ∉ K → A.Fits H x f := by
    by_cases v : x ∈ K
    · exact ⟨fun _ => 1,fun j => (j v).elim⟩
    obtain ⟨f,l⟩ := A.fits h P e v k
    exact ⟨f,fun _ => l⟩
  choose f a using b
  have := e.compactSpace
  have m : IsClosed K := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K) |>.isClosed
  refine ⟨fun x => f x x,fun x u => ?_⟩
  have t := a x u
  filter_upwards [eventually_eventually_nhds.mpr t,t.self_of_nhds.1,
    m.isOpen_compl.mem_nhds u] with y j v q
  rw [v]
  exact A.unique h P e q (a y q) j

def Labels.normalize (w : G) : Labels K c where
  read i u := A.read i u * (if i then 1 else w)
  prim i u h := (A.prim i u h).right _

def Labels.generators (P : Projection K n) :=
  {a : G | ∃ U V : rooms P.shadow, a = A.onRegion U * (A.onRegion V)⁻¹}

theorem Labels.region_reduction (h : FlatOff K c) (P : Projection K n) (e : Angle ≃ₜ K) :
    Reduces K c (Subgroup.closure (A.generators P)) := by
  have : Nonempty K := ⟨e 0⟩
  have j := P.euler ⟨e⟩
  have := j.1
  have t := (rooms_count (P.shadow_closed ⟨e⟩)).2.trans j.2
  obtain ⟨⟨U⟩,_⟩ := Nat.card_pos_iff.mp
    (show 0 < Nat.card (rooms P.shadow) by rw [Nat.card_coe_set_eq,t];omega)
  apply (A.normalize (A.onRegion U)⁻¹).reduces h P e
  intro x a b
  obtain ⟨V,l⟩ := A.range P a b ⟨e⟩
  apply Subgroup.subset_closure
  refine ⟨V,U,?_⟩
  simp [normalize,value,← l,mul_assoc]

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
