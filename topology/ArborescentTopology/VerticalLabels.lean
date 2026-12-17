import ArborescentTopology.Hidden

/-!
# A constant transition on the cylinder over each complementary region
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

variable {f g : RoundThree → G}

theorem compare {X : Type} [TopologicalSpace X] {V : Set X} (k : IsPreconnected V)
    {j : X → RoundThree} (r : ContinuousOn j V)
    (a : ∀ x ∈ V, PrimitiveAt c f (j x)) (b : ∀ x ∈ V, PrimitiveAt c g (j x))
    {x y : X} (h : x ∈ V) (l : y ∈ V) :
    (f (j x))⁻¹ * g (j x) = (f (j y))⁻¹ * g (j y) := by
  refine k.induction₂ (fun u v => (f (j u))⁻¹ * g (j u) = (f (j v))⁻¹ * g (j v))
    ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) h l
  intro u m
  filter_upwards [(r u m).eventually (a _ m),(r u m).eventually (b _ m)] with v d e
  rw [← d,← e,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

structure Labels (K : Set RoundThree) (c : Cochain RoundThree G) where
  read : Bool → RoundThree → G
  prim : ∀ i x, x ∈ visible K i → PrimitiveAt c (read i) x

theorem FlatOff.labels [Nonempty K] [CompactSpace K] (h : FlatOff K c) (P : Projection K n) :
    Nonempty (Labels K c) := by
  choose f j using h.primitive P
  exact ⟨f,j⟩

namespace Labels

variable (A : Labels K c)

def value (x) := (A.read true x)⁻¹ * A.read false x

def onRegion (U : rooms P.shadow) : G := A.value (atHeight U.prop.2.1.nonempty.choose 0)

theorem side (i : Bool) (x : Boundary) (a : x ∉ P.shadow) (t : ℝ) :
    atHeight x t ∈ visible K i :=
  (clear_iff i P).mpr fun y r => (a ⟨y,r⟩).elim

theorem constant (U : rooms P.shadow) (u : p ∈ U.val) (t : ℝ) :
    A.value (atHeight p t) = A.onRegion U := by
  have v (i : Bool) (x : Boundary × ℝ) (b : x ∈ U.val ×ˢ Set.univ) :
      PrimitiveAt c (A.read i) (atHeight x.1 x.2) :=
    A.prim i _ (side (P := P) _ _ (Set.disjoint_left.mp U.prop.2.2.1 b.1) _)
  exact compare (U.prop.2.1.isPreconnected.prod isPreconnected_univ)
    atHeight_cont.continuousOn (v true) (v false) (x := (p,t))
    (y := (U.prop.2.1.nonempty.choose,0)) ⟨u,trivial⟩ ⟨U.prop.2.1.nonempty.choose_spec,trivial⟩

theorem range [Nonempty K] (P : Projection K n)
    (a : x ∈ visible K true) (b : x ∈ visible K false)
    (k : IsCircle K) : ∃ U : rooms P.shadow, A.value x = A.onRegion U := by
  obtain ⟨p,h,t,rfl⟩ := overlap P a b
  exact ⟨⟨_,room (P.shadow_closed k) h⟩,A.constant _ (mem_connectedComponentIn h) _⟩

end Labels

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
