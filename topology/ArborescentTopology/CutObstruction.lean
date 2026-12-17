import ArborescentTopology.PortTranslations

/-!
# A connected cut space gives a nonzero period on the reglued manifold
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]

def Vanishing (W : Type) [TopologicalSpace W] :=
  ∀ {G : Type} [AddCommGroup G] {c : Cochain W G}, Closed c → Exact c

theorem vanishing (m : ClosedThree W) (w : W)
    (a : Subsingleton (Group.Abelianization (FundamentalGroup W w))) : Vanishing W := by
  obtain ⟨t⟩ := m.charts
  have := m.connected
  have := ChartedSpace.locallyPathConnectedSpace Space W
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := W)
  intro G _ c h
  have z : Closed (0 : Cochain W G) := by
    refine Exact.closed ⟨0,fun _ => Eventually.of_forall fun _ => ?_⟩
    simp
  have u : evaluate h w = evaluate z w := by
    apply AddMonoidHom.ext
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  have p := (same_evaluation h z w).mpr u
  rwa [sub_zero] at p

/-- Identifying two copies of a cutting torus, with no other identifications. -/
structure Cut (q : X → W) (l r : Torus → X) : Prop where
  left : IsEmbedding l
  right : IsEmbedding r
  separate : Disjoint (Set.range l) (Set.range r)
  quotient : IsQuotientMap q
  fibers : ∀ x y, q x = q y ↔ x = y ∨
    (∃ t, x = l t ∧ y = r t) ∨ ∃ t, x = r t ∧ y = l t

variable {q : X → W} {l r : Torus → X} (d : Cut q l r)

include d

theorem Cut.turn [NormalSpace X] [T2Space X] :
    ∃ (f : X → ℝ) (g : W → Angle), Continuous f ∧ Continuous g ∧
      g ∘ q = phase ∘ f ∧ (∀ t, f (l t) = 0) ∧ (∀ t, f (r t) = 2) := by
  obtain ⟨u,b,c,_⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range d.left.continuous).isClosed
    (isCompact_range d.right.continuous).isClosed d.separate
  let f (x : X) := 2*u x
  have a : Continuous f := continuous_const.mul u.continuous
  have h (t) : f (l t) = 0 := by
    have := b (show l t ∈ Set.range l from ⟨_,rfl⟩)
    simp [f,this]
  have k (t) : f (r t) = 2 := by
    have := c (show r t ∈ Set.range r from ⟨_,rfl⟩)
    simp [f,this]
  have p (t) : phase (f (l t)) = phase (f (r t)) := by
    rw [h,k,phase_iff]
    exact ⟨-1,by norm_num⟩
  let g := phase ∘ f ∘ Function.surjInv d.quotient.surjective
  have e : g ∘ q = phase ∘ f := by
    have a (x y) (m : q x = q y) : phase (f x) = phase (f y) := by
      rcases (d.fibers x y).mp m with rfl|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
      · rfl
      · exact p t
      exact (p t).symm
    exact funext fun _ => a _ _ (Function.rightInverse_surjInv d.quotient.surjective _)
  exact ⟨f,g,a,d.quotient.continuous_iff.mpr (by rw [e];exact phase_quotient.continuous.comp a),
    e,h,k⟩

theorem Cut.nonzero [NormalSpace X] [T2Space X] [PreconnectedSpace X] :
    ∃ c : Cochain W ℤ, Closed c ∧ ¬Exact c := by
  obtain ⟨f,g,a,b,e,h,k⟩ := d.turn
  refine ⟨_,(turn_closed (1 : ℤ)).pullback b,?_⟩
  rintro ⟨v,u⟩
  have z : Potential (pull (turnCount (1:ℤ)) (g ∘ q)) (winding 1 ∘ f) := by
    rw [e]
    exact (winding_potential (1:ℤ)).pullback a
  have j := z.unique (u.pullback d.quotient.continuous) (l 0) (r 0)
  have w : q (l 0) = q (r 0) := (d.fibers _ _).mpr (.inr (.inl ⟨0,rfl,rfl⟩))
  norm_num [Function.comp_apply,h,k,w,winding] at j

theorem Cut.separates [CompactSpace X] [T2Space X] (m : ClosedThree W) (w : W)
    (h : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    ¬PreconnectedSpace X := by
  intro b
  obtain ⟨_,u,v⟩ := d.nonzero
  exact v (vanishing m w h u)

end Jones.Arborescent.Pillow.Geometry.Graph
