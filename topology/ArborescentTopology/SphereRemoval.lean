import ArborescentTopology.FiveComplement

/-!
# Removal of surgery summands from three-manifolds along arbitrary systems of spheres
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Periods Holonomy Direct

variable {W X Y U V Z : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Z] {i j m n : ℤ}

/-- Match two trees of sphere cuts, keeping some pieces up to
homeomorphism and replacing each selected surgery by a three-sphere. -/
inductive SphereRemoval : (W Z : Type) → [TopologicalSpace W] → [TopologicalSpace Z] → ℤ → Prop
  | keep {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
      (c : ClosedThree W) (e : W ≃ₜ Z) : SphereRemoval W Z 0
  | discard {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
      (e : W ≃ₜ trefoilSurgery.Space) (f : Z ≃ₜ RoundThree) : SphereRemoval W Z 1
  | pair {W X Y Z U V : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V] {i j : ℤ}
      (c : ClosedThree W) (d : ClosedThree Z) (p : SphereSum W X Y) (q : SphereSum Z U V)
      (l : SphereRemoval X U i) (r : SphereRemoval Y V j) : SphereRemoval W Z (i+j)

theorem SphereRemoval.manifolds (h : SphereRemoval W Z i) : ClosedThree W ∧ ClosedThree Z := by
  cases h with
  | keep c e => exact ⟨c,c.move e⟩
  | discard e f => exact ⟨surgery_manifold.move e.symm,round_manifold.move f.symm⟩
  | pair c d _ _ _ _ => exact ⟨c,d⟩

theorem SphereRemoval.group (h : SphereRemoval W Z i) (w : W) (z : Z) :
    FiveComplement (FundamentalGroup W w) (FundamentalGroup Z z) i := by
  induction h with
  | keep c e =>
    have := c.compact
    have := c.separated
    have := (c.move e).separated
    have := (c.move e).paths
    obtain ⟨f⟩ := Alexander.loop_equivalence e w
    exact .keep (f.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _))
  | discard e f =>
    have := simple_of_round ⟨f⟩
    exact .discard ((SphereFactors.single e).group w) inferInstance
  | pair c d p q l r a b =>
    obtain ⟨f,g⟩ := l.manifolds
    obtain ⟨u,v⟩ := r.manifolds
    obtain ⟨x⟩ := f.paths.nonempty
    obtain ⟨y⟩ := u.paths.nonempty
    obtain ⟨s⟩ := g.paths.nonempty
    obtain ⟨t⟩ := v.paths.nonempty
    obtain ⟨J⟩ := p.product c f u x y w
    obtain ⟨K⟩ := q.product d g v s t z
    exact (a x s).join (b y t) J K

def Removes (W : Type) [TopologicalSpace W] (i : ℤ) :=
  ∃ (Z : Type) (_ : TopologicalSpace Z), SphereRemoval W Z i

theorem Removes.summand (h : Removes W i) (w : W) : FiveSummand (FundamentalGroup W w) i := by
  obtain ⟨_,_,p⟩ := h
  obtain ⟨z⟩ := p.manifolds.2.paths.nonempty
  exact (p.group w z).summand

theorem SphereRemoval.remainder (h : SphereRemoval W Z i) (w : W) (z : Z)
    (a : Reduced.GroupCounts (FundamentalGroup W w) n m) :
    Reduced.GroupCounts (FundamentalGroup Z z) (n-i) (m-i) ∧
      (i = m ↔ ¬ Reduced.HasFive (FundamentalGroup Z z)) :=
  (h.group w z).remainder a

end Jones.Arborescent.Pillow.Geometry.Graph
