import ArborescentTopology.SphereRestore

/-!
# A connected sum with collared ball charts lifts to a sphere sum of the standard covers
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

variable {M : Set RoundThree}

def LiftedSum (W : Type) [TopologicalSpace W] (L M : Set RoundThree) :=
  ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : CompactSpace X) (_ : CompactSpace Y) (_ : T2Space X) (_ : T2Space Y)
      (p : X → RoundThree) (q : Y → RoundThree) (δ : X → X) (γ : Y → Y),
    BranchMap p δ L ∧ Standard δ ∧ LocalExtension X ∧
    BranchMap q γ M ∧ Standard γ ∧ LocalExtension Y ∧ SphereSum W X Y

theorem LiftedSum.move (h : LiftedSum W L M) (e f : RoundThree ≃ₜ RoundThree) :
    LiftedSum W (e '' L) (f '' M) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,i,s,q,j,t,n⟩ := h
  exact ⟨_,_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    _,_,_,_,p.transport e,i,s,q.transport f,j,t,n⟩

theorem path_of_cover [CompactSpace W] (k : BranchMap r τ K) (l : LocalExtension W)
    (u : K.Nonempty) [T2Space W] : PathConnectedSpace W := by
  have := round_connected
  have := k.connected u
  have := l.local_paths
  exact PathConnectedSpace.of_locallyPathConnectedSpace

theorem LiftedSum.covers (h : LiftedSum W L M) (a : L.Nonempty) (b : M.Nonempty) :
    AdmissibleCover L ∧ AdmissibleCover M := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,i,s,q,j,t,_⟩ := h
  exact ⟨⟨_,_,inferInstance,inferInstance,_,_,p,i,s,path_of_cover p s a⟩,
    ⟨_,_,inferInstance,inferInstance,_,_,q,j,t,path_of_cover q t b⟩⟩

variable [CompactSpace W] [T2Space W]

theorem half_lift [ConnectedSpace W] (a : StandardNear A poles) (b : StandardNear B poles)
    (k : BranchMap r τ (halves A B)) (j : Standard τ) (l : LocalExtension W) :
    LiftedSum W (halves A rays) (halves rays B) := by
  obtain ⟨d,⟨F⟩⟩ := bridge a b k j
  let G := reference F.bound
  have p := restore_halves F k G surface_cover a b radial_edge radial_edge
  have q := restore_halves G surface_cover F k radial_edge radial_edge a b
  have := side_compact k false
  have := side_compact k true
  have := side_compact surface_cover false
  have := side_compact surface_cover true
  have s := (F.cut k l false).2
  have t := (F.cut k l true).2
  exact ⟨_,_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,_,_,_,
    p,crossed_standard F G k surface_cover p j ProductSphere.standard,
    exchange_extension F G k surface_cover s (diameter_local true),
    q,crossed_standard G F surface_cover k q ProductSphere.standard j,
    exchange_extension G F surface_cover k (diameter_local false) t,
    _,_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,_,_,_,
    F.edge_embed _,F.edge_embed _,F.joint k,side_spans _,restore_first F k,restore_second F k⟩

theorem ball_lift (h : BallSum K L M) (k : BranchMap r τ K) (j : Standard τ)
    (l : LocalExtension W) : LiftedSum W L M := by
  have := path_of_cover k l h.1.connected.nonempty
  obtain ⟨_,A,B,e,f,g,a,b,t,u,v⟩ := h
  have k' := k.transport e.symm
  rw [← t,Screen.image_inverse] at k'
  have w := (half_lift a b k' j l).move f (swapBalls.trans g)
  have s : (swapBalls.trans g) '' halves rays B = M := by
    change (fun x => g (swapBalls x)) '' _ = _
    rw [← Set.image_image,swap_halves,v]
  rwa [u,s] at w

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {s : X → RoundThree} {δ : X → X}
    {t : Y → RoundThree} {η : Y → Y}

omit [CompactSpace W] [T2Space W] in
theorem LiftedSum.standard (h : LiftedSum W L M) (p : BranchMap s δ L) (i : Standard δ)
    (q : BranchMap t η M) (j : Standard η) :
    SphereSum W X Y ∧ LocalExtension X ∧ LocalExtension Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,u,c,b,v,d,w⟩ := h
  obtain ⟨e,_⟩ := Comparison.unique a p u i
  obtain ⟨f,_⟩ := Comparison.unique b q v j
  exact ⟨w.move e f,c.retract e.continuous e.symm.continuous e.apply_symm_apply,
    d.retract f.continuous f.symm.continuous f.apply_symm_apply⟩

theorem ball_product (h : BallSum K L M) (k : BranchMap r τ K) (j : Standard τ)
    (l : LocalExtension W) (p : BranchMap s δ L) (u : Standard δ)
    (q : BranchMap t η M) (v : Standard η) (x : X) (y : Y) (w : W) :
    SphereSum W X Y ∧ Nonempty (Holonomy.FreeJoin (FundamentalGroup X x)
      (FundamentalGroup Y y) (FundamentalGroup W w)) := by
  obtain ⟨n,f,g⟩ := (ball_lift h k j l).standard p u q v
  obtain ⟨_,a,b⟩ := h.geometric
  have := path_of_cover k l h.1.connected.nonempty
  have := path_of_cover p f a.connected.nonempty
  have := path_of_cover q g b.connected.nonempty
  exact ⟨n,n.group l f g x y w⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
