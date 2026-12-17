import ArborescentTopology.ProjectionMap

/-!
# Prescribing upper points anywhere off the undercrossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding CircuitOrder LocalCrossing

variable {K : Set RoundThree} {n : ℕ}

attribute [local irreducible] Ball.pt hem atHeight

variable (D : Crossings K n) {m : ℕ}

namespace Crossings

theorem include_samples (t : Projection K n) (k : IsCircle K) (z : 0 < n)
    (v : Fin m → K) (d : ∀ i j, v i ≠ D.lo j) :
    ∃ P : HeightPair K, ∀ i, ∃ x, (v i).val = P.layer.run (0,x) := by
  obtain ⟨e⟩ := k
  have := Periods.angle_extension.local_paths
  have := e.locallyPathConnectedSpace
  have := e.compactSpace
  have b := IsCircle.connected (show IsCircle K from ⟨e⟩)
  have := isConnected_iff_connectedSpace.mp b
  obtain ⟨B,c,_,u,h⟩ := D.neighborhoods
  let U := (⋃ j, B j) ∪ Set.range v
  let V := (interior U)ᶜ
  have a : IsClosed U := (isClosed_iUnion_of_finite c).union (Set.finite_range v).isClosed
  have y : IsClosed V := isOpen_interior.isClosed_compl
  have l (i) : D.lo i ∉ U := by
    rintro (p|⟨j,w⟩)
    · obtain ⟨j,k⟩ := Set.mem_iUnion.mp p
      exact h j i k
    exact d j i w
  have g (i) : D.hi i ∈ U := .inl (Set.mem_iUnion.mpr ⟨i,interior_subset (u i)⟩)
  have f : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x =>
    or_iff_not_imp_left.mpr fun w j => w (interior_subset j)
  have j : Subtype.val '' U ∪ Subtype.val '' V = K := by
    rw [← Set.image_union,f,Set.image_univ,Subtype.range_coe]
  let i : Fin n := ⟨0,z⟩
  obtain ⟨x,_,p⟩ := isPreconnected_closed_iff.mp isPreconnected_univ U V a y f.symm.subset
    ⟨D.hi i,Set.mem_univ _,g i⟩ ⟨D.lo i,Set.mem_univ _,fun w => l i (interior_subset w)⟩
  obtain ⟨q,s,r⟩ := D.separate (V := V) l (fun i w => w
    (interior_mono ((Set.subset_iUnion _ i).trans Set.subset_union_left) (u i)))
  let A : Passes K := ⟨_,_,a.isCompact.image continuous_subtype_val,
    y.isCompact.image continuous_subtype_val,j,
    ⟨x.val,⟨x,p.1,rfl⟩,x,p.2,rfl⟩,q,s,r⟩
  obtain ⟨P,w⟩ := A.pair t b
  refine ⟨P,fun i => ?_⟩
  obtain ⟨x,L,_⟩ := coordinates (P.positive _ (v i).prop)
  exact ⟨x,((P.ends _ (P.positive _ (v i).prop) L).1.mpr
    ((w _ (v i).prop).mpr ⟨_,Or.inr (Set.mem_range_self i),rfl⟩)).symm⟩

def Determines (v : Fin m → K) : Prop :=
  ∀ G, D.Follows G → (∀ j, v j ∈ G) → G = Set.univ

theorem point_seeds (t : Projection K n) (k : IsCircle K) (z : 0 < n)
    {v : Fin m → K} (d : ∀ i j, v i ≠ D.lo j) (a : D.Determines v) :
    ∃ P : HeightPair K, Nonempty (P.caps.Seeds m) := by
  obtain ⟨P,p⟩ := D.include_samples t k z v d
  choose x u using p
  have b (i) : P.caps.cap false (pt 1 (x i)) = (v i).val :=
    (P.caps.wall false (x i)).trans (u i).symm
  refine ⟨P,⟨fun i => pt 1 (x i),fun i => by rw [b];exact (v _).prop,?_⟩⟩
  intro W _ _ _ r τ S h E _ p f g c l j d y k
  let R := S.roof l j
  obtain ⟨T⟩ := P.layer.travel h
  obtain ⟨A⟩ := R.propagate T c
  have all : A.good = Set.univ := a _ (D.follows P h c A)
    (fun i => (A.upper h c (u i)).mpr (d i))
  obtain ⟨z,rfl⟩ := P.caps.clear false k
  let w : K := ⟨_,k⟩
  have e : w.val = P.layer.run (0,z) := P.caps.wall false z
  exact (A.upper h c e).mp (by rw [all];exact Set.mem_univ _)

end Crossings

end Jones.Arborescent.Pillow.Geometry.Screen
