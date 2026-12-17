import ArborescentTopology.PortUnion

/-!
# Splitting off the last half of a boundary collar
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] {i : Torus → X}

def halfBand (b : Bool) : Band → Band := Prod.map (SumBall.scale b) id

theorem half_embedding (b) : IsEmbedding (halfBand b) :=
  ((scale_continuous b).isClosedEmbedding (scale_inj b)).isEmbedding.prodMap IsEmbedding.id

theorem half_base (t) : halfBand false (base t) = base t :=
  Prod.ext (Subtype.ext (by simp [halfBand,base,SumBall.scale,bit])) rfl

theorem half_wall (t) : halfBand true (atWall t) = atWall t :=
  Prod.ext (Subtype.ext (by norm_num [halfBand,atWall,SumBall.scale,bit])) rfl

theorem half_meet (u v) :
    halfBand false u = halfBand true v ↔ ∃ t, u = atWall t ∧ v = base t := by
  simp only [halfBand,Prod.map,Prod.mk.injEq,scale_meet,id_eq]
  constructor
  · rintro ⟨⟨h,k⟩,e⟩
    exact ⟨v.2,Prod.ext h e,Prod.ext k rfl⟩
  rintro ⟨t,rfl,rfl⟩
  exact ⟨⟨rfl,rfl⟩,rfl⟩

namespace Strip

variable (S : Strip i)

def rest := (S.place '' {z | 0 < z.1})ᶜ

instance [CompactSpace X] : CompactSpace S.rest :=
  isCompact_iff_compactSpace.mp S.inner.isClosed_compl.isCompact

theorem outside (z : Band) : S.place z ∈ S.rest ↔ z.1 = 0 := by
  unfold rest
  rw [Set.mem_compl_iff,S.embed.injective.mem_set_image]
  exact ⟨fun h => le_antisymm (not_lt.mp h) z.1.prop.1,fun e => by
    change ¬0 < z.1
    rw [e];exact lt_irrefl _⟩

def foot (t : Torus) : S.rest := ⟨S.place (base t),(S.outside _).mpr rfl⟩

theorem whole : Joint S.foot base (Subtype.val : S.rest → X) S.place := by
  refine ⟨IsEmbedding.subtypeVal,S.embed,fun x y => ?_⟩
  constructor
  · intro h
    have e : y.1 = 0 := (S.outside y).mp (h ▸ x.prop)
    have k : y = base y.2 := Prod.ext e rfl
    exact ⟨y.2,Subtype.ext (h.trans (congrArg S.place k)),k⟩
  rintro ⟨t,rfl,rfl⟩
  rfl

theorem first : Joint S.foot base (Subtype.val : S.rest → X) (S.place ∘ halfBand false) := by
  refine ⟨IsEmbedding.subtypeVal,S.embed.comp (half_embedding _),fun x y => ?_⟩
  rw [Function.comp_apply,S.whole.meet]
  constructor
  · rintro ⟨t,h,k⟩
    exact ⟨t,h,(half_embedding false).injective (k.trans (half_base t).symm)⟩
  rintro ⟨t,h,rfl⟩
  exact ⟨t,h,half_base _⟩

theorem covers : Spans (Subtype.val : S.rest → X) S.place := by
  intro x
  by_cases a : x ∈ S.rest
  · exact .inl ⟨⟨x,a⟩,rfl⟩
  obtain ⟨z,_,e⟩ := Set.notMem_compl_iff.mp a
  exact .inr ⟨z,e⟩

variable [CompactSpace X] [T2Space X]

theorem cut : ∃ f : X → X, Joint i base f (S.place ∘ halfBand true) ∧
    Spans f (S.place ∘ halfBand true) := by
  obtain ⟨f,c,h,k⟩ := S.whole.map S.first S.covers
  refine ⟨f,⟨c,S.embed.comp (half_embedding _),?_⟩,?_⟩
  · intro x y
    constructor
    · intro a
      rcases S.covers x with ⟨w,rfl⟩|⟨u,rfl⟩
      · rw [h,Function.comp_apply,S.whole.meet] at a
        obtain ⟨t,_,e⟩ := a
        have m := congrArg (fun z : Band => (z.1:ℝ)) e
        simp [halfBand,SumBall.scale,bit,base] at m
        linarith [y.1.prop.1]
      rw [k,Function.comp_apply,Function.comp_apply,S.embed.injective.eq_iff,half_meet] at a
      obtain ⟨t,rfl,rfl⟩ := a
      exact ⟨t,S.wall t,rfl⟩
    rintro ⟨t,rfl,rfl⟩
    rw [← S.wall,k,Function.comp_apply,Function.comp_apply,
      (half_meet _ _).mpr ⟨t,rfl,rfl⟩]
  intro x
  rcases S.covers x with ⟨w,rfl⟩|⟨⟨s,t⟩,rfl⟩
  · exact .inl ⟨_,h w⟩
  obtain ⟨b,u,rfl⟩ := scale_onto s
  cases b
  · exact .inl ⟨_,k (u,t)⟩
  exact .inr ⟨(u,t),rfl⟩

end Strip

end Jones.Arborescent.Pillow.Geometry.Graph
