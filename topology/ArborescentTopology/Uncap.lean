import ArborescentTopology.HalfCover

/-!
# Cutting an arbitrary collared tangle out of its standard closed cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Extremal
attribute [local irreducible] Ball.pt hem

variable {A : Set Ball}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {s : Y → RoundThree} {ρ : Y → Y}

theorem atWall_embedding : IsEmbedding atWall :=
  ((show Continuous atWall from continuous_const.prodMk continuous_id).isClosedEmbedding
    fun _ _ e => congrArg Prod.snd e).isEmbedding

theorem cut_front {K U : Set RoundThree} (a : ∀ x, hemi false x ∈ K ↔ x ∈ A)
    (o : IsOpen U) (v : ∀ p, hemi false (pt 1 p) ∈ U) (u : ∀ z ∈ U, z ∈ closeCap flat ↔ z ∈ K)
    (d : BranchMap s ρ K) (j : Standard ρ)
    (l : LocalExtension Y) : ∃ U : Piece A, Axial U.cover ∧ LocalExtension U.X := by
  have collar := cap_collar o v u d j
  obtain ⟨X,_,_,_,p,τ,i,c,k,q,v,m⟩ := restrict_cap a d
  obtain ⟨g,f,h,e,u,b,t⟩ := collar
  have P (z) : g z ∈ Set.range i := by
    rw [m]
    exact ⟨_,(e z).symm⟩
  choose r J using P
  have w : IsEmbedding r := k.of_comp_iff.mp
    (by rw [show i ∘ r = g from funext J];exact h)
  have y (z) : p (r z) = f z := by
    apply (hemi_embed false).injective
    rw [← q,J,e]
  have x (z) : r (reflectBand z) = τ (r z) := by
    apply k.injective
    rw [J,v,J,u]
  let port := r ∘ atWall
  have o (z) : p (port z) = pt 1 (forget z) := (y _).trans (b z)
  have R (z) : τ (port z) = port (-z) := (x (atWall z)).symm
  have B (z) : (∃ h, pt 1 h = p z) ↔ z ∈ Set.range port := by
    constructor
    · rintro ⟨h,L⟩
      obtain ⟨t,rfl⟩ := pillow.quotient.surjective h
      rcases (c.orbit _ _).mp (L.symm.trans (o t).symm) with s|s
      · exact ⟨t,s.symm⟩
      exact ⟨-t,((R t).symm.trans s.symm)⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,(o t).symm⟩
  let C : TangleCover X A := ⟨p,τ,port,c,w.comp atWall_embedding,o,R,B⟩
  have W (t' : Torus) : Set.range r ∈ 𝓝 (port t') := by
    have H : Set.range f ∈ 𝓝 (p (port t')) := by
      change Set.range f ∈ 𝓝 (p (r (atWall t')))
      rw [y]
      exact t _
    filter_upwards [c.quotient.continuous.continuousAt.eventually H] with z u
    obtain ⟨b,e⟩ := u
    rcases (c.orbit _ _).mp (e.symm.trans (y b).symm) with p|p
    · exact ⟨b,p.symm⟩
    exact ⟨_,(x b).trans p.symm⟩
  have I' (z) (u : z ∉ Set.range port) : Set.range i ∈ 𝓝 (i z) := by
    rw [m]
    apply d.quotient.continuous.continuousAt
    rw [q]
    exact hemi_interior (mt (B z).mp u)
  refine ⟨⟨X,C⟩,⟨⟨⟨r,w,fun _ => rfl,W⟩,x⟩,?_⟩,?_⟩
  · intro z t H
    exact Axis.pull k (I' _ t) v (j _ ((v z).symm.trans (congrArg i H)))
  intro z V t
  by_cases u : z ∈ Set.range port
  · obtain ⟨q,rfl⟩ := u
    exact band_near w (W q) t
  exact extend_chart l k (I' z u) t

theorem uncap (a : Collared A) (d : BranchMap s ρ (closeCap A)) (j : Standard ρ)
    (l : LocalExtension Y) : ∃ U : Piece A, Axial U.cover ∧ LocalExtension U.X := by
  obtain ⟨U,o,v,u⟩ := common_cap a
  exact cut_front (hemi_mem a) o (fun p => by rw [hemi_wall];exact v _) u d j l

end Jones.Arborescent.Pillow.Geometry.Comparison
