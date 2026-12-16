import ArborescentTopology.AnnularPort

/-!
# Matching the lifted annuli in a horizontal sum and recovering the outer torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open Ball SumBall
attribute [local instance] two_pos
attribute [local irreducible] pt act SumBall.embed ringAt

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set Ball}
variable (C : TangleCover X A) (D : TangleCover Y B)

def attachments : Ports Tube X Y :=
  ⟨C.port ∘ belt true,D.port ∘ belt false,C.embedding.comp (belt_embedding _),
    D.embedding.comp (belt_embedding _)⟩

theorem attach_match :
    Match (attachments C D) C D (SumBall.embed false) (SumBall.embed true) := by
  refine ⟨embed_embedding false,embed_embedding true,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨i,x,h⟩ := embed_onto w
    cases i
    · exact .inl ⟨x,h⟩
    exact .inr ⟨x,h⟩
  · intro v
    change SumBall.embed false (C.map (C.port (belt true v))) = SumBall.embed true (D.map (D.port (belt false v)))
    rw [C.over,D.over,fold_def,fold_def]
    exact (embed_meet ..).mpr ⟨_,rfl,rfl⟩
  · intro v
    change (attachments C D).left (C.deck (C.port (belt true v))) =
      (attachments C D).right (D.deck (D.port (belt false v)))
    rw [C.equivariant,D.equivariant,belt_neg,belt_neg]
    exact (attachments C D).seam _
  intro x y e
  obtain ⟨d,a,_⟩ := (embed_meet ..).mp e
  obtain ⟨t,rfl⟩ := (C.boundary x).mp ⟨_,a.symm⟩
  rw [C.over,pt_eq] at a
  obtain ⟨v,rfl⟩ := over_disk true t (a.2.resolve_left one_ne_zero)
  exact ⟨v,rfl⟩

def belts (z : Bool × Tube) := belt z.1 z.2

theorem belts_quotient : IsQuotientMap belts := by
  apply IsQuotientMap.of_surjective_continuous
  · intro t
    obtain ⟨i,v,h⟩ := belt_onto t
    exact ⟨(i,v),h⟩
  exact continuous_prod_of_discrete_left.mpr fun i => (belt_embedding i).continuous

def sides (z : Bool × Tube) : (attachments C D).Space :=
  if z.1 then (attachments C D).right (D.port (belt true z.2))
  else (attachments C D).left (C.port (belt false z.2))

theorem sides_continuous : Continuous (sides C D) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  cases i
  · exact (attachments C D).left_continuous.comp
      (C.embedding.continuous.comp (belt_embedding false).continuous)
  exact (attachments C D).right_continuous.comp
      (D.embedding.continuous.comp (belt_embedding true).continuous)

theorem side_meet (v w : Tube) :
    sides C D (false,v) = sides C D (true,w) ↔ belt false v = belt true w := by
  change (attachments C D).left (C.port (belt false v)) =
    (attachments C D).right (D.port (belt true w)) ↔ _
  rw [(attachments C D).meet]
  constructor
  · rintro ⟨z,l,r⟩
    have e : belt false v = belt true z := C.embedding.injective l
    have f : belt true w = belt false z := D.embedding.injective r
    rw [belt_inj f,e]
  intro h
  have t := belt_inj h
  subst w
  exact ⟨v,congrArg C.port h,congrArg D.port h.symm⟩

theorem sides_eq (u v : Bool × Tube) : sides C D u = sides C D v ↔ belts u = belts v := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  cases i <;> cases j
  · exact (attachments C D).left_inj.eq_iff.trans C.embedding.injective.eq_iff
  · exact side_meet C D x y
  · rw [eq_comm,side_meet,eq_comm]
    rfl
  · exact (attachments C D).right_inj.eq_iff.trans D.embedding.injective.eq_iff

def outer : Torus → (attachments C D).Space :=
  sides C D ∘ Function.surjInv belts_quotient.surjective

theorem outer_belts (v : Bool × Tube) : outer C D (belts v) = sides C D v :=
  (sides_eq C D _ _).mpr (Function.rightInverse_surjInv belts_quotient.surjective _)

theorem outer_left (v : Tube) :
    outer C D (belt false v) = (attachments C D).left (C.port (belt false v)) :=
  outer_belts C D (false,v)

theorem outer_right (v : Tube) :
    outer C D (belt true v) = (attachments C D).right (D.port (belt true v)) :=
  outer_belts C D (true,v)

theorem outer_continuous : Continuous (outer C D) := by
  apply belts_quotient.continuous_iff.mpr
  rw [show outer C D ∘ belts = sides C D from funext (outer_belts C D)]
  exact sides_continuous C D

theorem outer_injective : Function.Injective (outer C D) := by
  intro u v
  obtain ⟨s,rfl⟩ := belts_quotient.surjective u
  obtain ⟨t,rfl⟩ := belts_quotient.surjective v
  rw [outer_belts,outer_belts,sides_eq]
  exact id

theorem outer_over (v : Torus) : (attach_match C D).map (outer C D v) = pt 1 (forget v) := by
  obtain ⟨i,z,rfl⟩ := belt_onto v
  cases i
  · rw [outer_left,Match.map_left,C.over,fold_def,embed_outer]
  · rw [outer_right,Match.map_right,D.over,fold_def,embed_outer]

theorem outer_swap (v : Torus) : (attach_match C D).deck (outer C D v) = outer C D (-v) := by
  obtain ⟨i,z,rfl⟩ := belt_onto v
  cases i
  · rw [outer_left,Match.deck_left,C.equivariant,belt_neg,outer_left]
  · rw [outer_right,Match.deck_right,D.equivariant,belt_neg,outer_right]

variable [CompactSpace X] [CompactSpace Y]

theorem outer_boundary (x : (attachments C D).Space) :
    (∃ p, pt 1 p = (attach_match C D).map x) ↔ x ∈ Set.range (outer C D) := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨v,rfl⟩ := forget_onto p
    have e := (outer_over C D v).trans h
    rcases ((attach_match C D).branched.orbit _ _).mp e.symm with rfl|rfl
    · exact ⟨v,rfl⟩
    · exact ⟨-v,(outer_swap C D v).symm⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,(outer_over C D v).symm⟩

def horizontal_sum [T2Space X] [T2Space Y] : TangleCover (attachments C D).Space (join A B) where
  map := (attach_match C D).map
  deck := (attach_match C D).deck
  port := outer C D
  branch := (attach_match C D).branched
  embedding := ((outer_continuous C D).isClosedEmbedding (outer_injective C D)).isEmbedding
  over := outer_over C D
  equivariant := outer_swap C D
  boundary := outer_boundary C D

end Jones.Arborescent.Pillow.Geometry.Branched
