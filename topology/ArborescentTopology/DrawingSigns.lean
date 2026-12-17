import ArborescentTopology.ReadingSigns

/-!
# The normalized coefficients of the actual spherical projections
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
variable {K L : Set RoundThree} {n : ℕ} {a : Poly}

/-- Every numbering of the double points and every traversal, with
signs recovered from oriented local charts and the order in each fibre. -/
def Displays (K : Set RoundThree) (n : ℕ) (a : Poly) :=
  ∀ (D : Crossings K n) (u : Angle ≃ₜ K) (π : Equiv.Perm (Visit n)),
    Next (D.index u) π → ∀ j, Sense.normalized u D π j = coeff a j

theorem ordered (D : Crossings K n) (u : Angle ≃ₜ K) :
    ∃ π : Equiv.Perm (Visit n), Next (D.index u) π := by
  rcases Nat.eq_zero_or_pos n with rfl|k
  · exact ⟨Equiv.refl _,fun i => Fin.elim0 i.1⟩
  exact D.order u k

theorem Displays.reads (h : Displays K n a) (v : IsCircle K) (g : Projection K n) :
    Reads K n a := by
  obtain ⟨u⟩ := v
  obtain ⟨D⟩ := g.list
  obtain ⟨π,p⟩ := ordered D u
  exact ⟨D,u,π,Sense.signAt u D,true,p,h D u π p⟩

theorem Displays.unique {b : Poly} (h : Displays K n a) (l : Displays K n b)
    (v : IsCircle K) (g : Projection K n) (k) : coeff a k = coeff b k := by
  obtain ⟨u⟩ := v
  obtain ⟨D⟩ := g.list
  obtain ⟨π,p⟩ := ordered D u
  exact (h D u π p k).symm.trans (l D u π p k)

theorem no_crossings (h : Reads K 0 a) : Displays K 0 a := by
  obtain ⟨D,u,π,c,b,_,l⟩ := h
  intro E v τ _ j
  rw [Sense.normalized,empty_coefficient,← l j,empty_coefficient]
  cases b <;> simp

namespace Drawing

variable [Fintype α] [Fintype β] {B : Drawing d α} {C : Drawing e β}

theorem display (h : B.FollowsArrows) (g : B.Projected)
    (l : C.FollowsArrows) (j : C.Projected) (s : SingleCycle d e) (k : 0 < d.count+e.count) :
    Displays (B.closed C) (d.count+e.count) (Diagram.polynomial d e) := by
  intro D u π p
  have t : Nat.card (α ⊕ β) = d.count+e.count := by rw [Nat.card_sum,B.size,C.size]
  obtain ⟨R⟩ := reading t (B.crosses_view C) D u
  unfold Sense.normalized
  rw [← R.signs (visible g j)]
  exact coefficients h l s R k p

end Drawing

theorem positive_display (s : SingleCycle d e) (k : 0 < d.count+e.count) :
    ∃ K : Set RoundThree, Ambient (d.close e) K ∧ IsCircle K ∧ Projection K (d.count+e.count) ∧
      Displays K (d.count+e.count) (Diagram.polynomial d e) := by
  obtain ⟨α,t,B,h,g⟩ := marked d
  obtain ⟨β,w,C,l,j⟩ := marked e
  have a : IsCircle (B.closed C) := by
    obtain ⟨H,_,q⟩ := B.realize C
    rw [← q]
    exact (single_circle d e s).image _
  exact ⟨_,B.realize C,a,B.projection C,Drawing.display h g l j s k⟩

theorem display (P : Presentation K) (v : IsConnected K) :
    ∃ L, Ambient K L ∧ IsCircle L ∧ Projection L (P.left.count+P.right.count) ∧
      Displays L (P.left.count+P.right.count) P.coefficients := by
  rcases Nat.eq_zero_or_pos (P.left.count+P.right.count) with k|k
  · obtain ⟨L,h,t,r⟩ := realization P v
    obtain ⟨H,_,q⟩ := P.realizes.symm.trans h
    have c := (single_circle _ _ (P.single v)).image (H.atTime 1)
    rw [q] at c
    rw [k] at r t ⊢
    exact ⟨_,h,c,t,no_crossings r⟩
  obtain ⟨L,h,c,t,r⟩ := positive_display (P.single v) k
  exact ⟨L,P.realizes.trans h,c,t,r⟩

theorem family_display {p : ℕ} (a : 0 < n) (b : p ≤ n) :
    ∃ K, Ambient (Series.knot n p) K ∧ IsCircle K ∧ Projection K (11*(n+1)) ∧
      Displays K (11*(n+1)) (Series.poly n p) := by
  have k := Series.balls n p a b
  rw [← k]
  exact positive_display (Series.cycle _ _) (by omega)

theorem family_support (h : 0 < n) :
    ∃ K, Ambient (Series.knot n n) K ∧ IsCircle K ∧ Projection K (11*(n+1)) ∧
      ∀ (D : Crossings K (11*(n+1))) (u : Angle ≃ₜ K) (π : Equiv.Perm (Visit (11*(n+1)))),
        Next (D.index u) π → ∃ l r, r-l = 7*(n:ℤ)+6 ∧ Sense.normalized u D π l ≠ 0 ∧
          Sense.normalized u D π r ≠ 0 ∧ ∀ j, Sense.normalized u D π j ≠ 0 → l ≤ j ∧ j ≤ r := by
  obtain ⟨K,g,v,t,z⟩ := family_display h le_rfl
  refine ⟨K,g,v,t,fun D u π p => ?_⟩
  simp only [z D u π p]
  exact Series.span n h

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
