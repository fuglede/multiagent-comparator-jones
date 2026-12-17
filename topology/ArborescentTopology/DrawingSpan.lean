import ArborescentTopology.TraversalPolynomial

/-!
# Span and traversal realizations including crossing-free projections
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

open Raw.Laurent
variable {K L : Set RoundThree} {r l w : ℤ}

theorem empty_coefficient (π : Equiv.Perm (Visit 0)) (c : Fin 0 → Bool) (k : ℤ) :
    Bracket.polynomial π c k = if k = 0 then 1 else 0 := by
  have t (s) : loops π s = 0 := by
    let : IsEmpty (Circuit π s) := ⟨fun z => by
      obtain ⟨v,_⟩ := Quot.exists_rep z
      exact Fin.elim0 v.1⟩
    simp [loops]
  simp [Bracket.polynomial,Bracket.writhe,Bracket.power,Bracket.evaluate,t,circles,parity,eq_comm]

theorem empty_reads (P : Presentation K) (h : Ambient K L) (j : Projection L 0)
    (u : IsConnected K) : Reads L 0 P.coefficients := by
  obtain ⟨D⟩ := j.list
  obtain ⟨H,_,q⟩ := P.realizes.symm.trans h
  have c := (single_circle _ _ (P.single u)).image (H.atTime 1)
  rw [q] at c
  obtain ⟨e⟩ := c
  have z : crossings K = 0 := Nat.eq_zero_of_le_zero (HasProjection.bound ⟨L,h,j⟩)
  have f := (AtOne.jones_one_iff P).mpr ((crossings_zero_iff P u).mp z)
  exact ⟨D,e,Equiv.refl _,Fin.elim0,true,fun v => Fin.elim0 v.1,
    fun k => (empty_coefficient _ _ k).trans (f k).symm⟩

theorem realization (P : Presentation K) (u : IsConnected K) :
    ∃ L, Ambient K L ∧ Projection L (P.left.count+P.right.count) ∧
      Reads L (P.left.count+P.right.count) P.coefficients := by
  rcases Nat.eq_zero_or_pos (P.left.count+P.right.count) with k|k
  · have t := presented_projection P
    rw [k] at t ⊢
    obtain ⟨L,h,j⟩ := t
    exact ⟨L,h,j,empty_reads P h j u⟩
  exact presentation_reads P u k

theorem drawing_span (P : Presentation K) (u : IsConnected K) (b : Raw.FamilyPoly.Span P.coefficients w) :
    w ≤ (P.left.count:ℤ)+P.right.count := by
  obtain ⟨_,_,_,a⟩ := realization P u
  simpa only [Nat.cast_add] using a.span b

theorem drawing_width (P : Presentation K) (u : IsConnected K)
    (x : coeff P.coefficients l ≠ 0) (y : coeff P.coefficients r ≠ 0) :
    r - l ≤ (P.left.count:ℤ)+P.right.count := by
  obtain ⟨_,_,_,a⟩ := realization P u
  simpa only [Nat.cast_add] using (a.ends x y).bound

theorem family_drawing {n : ℕ} (a : 0 < n) (P : Presentation K) (u : IsConnected K)
    (x : ∀ j, coeff P.coefficients j = coeff (Series.poly n n) j) :
    7*n+6 ≤ P.left.count+P.right.count := by
  obtain ⟨l,r,v,t,w,_⟩ := Series.span n a
  have := drawing_width P u (l := l) (r := r) (by rwa [x]) (by rwa [x])
  omega

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
