import ArborescentTopology.DeckBands

/-!
# The local branch model survives an annular sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

theorem Interface.away_fixed {J : Interface Z} (p : Axial C) (q : Axial D)
    {τ : (J.sew C D).Space → (J.sew C D).Space}
    (l : ∀ x, τ ((J.sew C D).left x) = (J.sew C D).left (C.deck x))
    (r : ∀ x, τ ((J.sew C D).right x) = (J.sew C D).right (D.deck x))
    {u} (e : ¬J.Surface C D u) (j : τ u = u) : Axis τ u := by
  rcases (J.sew C D).sides u with ⟨x,rfl⟩|⟨x,rfl⟩
  · have k : x ∉ Set.range C.port := by rintro ⟨z,rfl⟩;exact e (.inl ⟨z,rfl⟩)
    have a : (J.sew C D).left x ∉ Set.range (J.sew C D).right := by
      rintro ⟨y,b⟩
      obtain ⟨z,rfl,_⟩ := (J.sew C D).meet.mp b.symm
      exact k ⟨J.l z,rfl⟩
    have d := (J.sew C D).left_inj ((l _).symm.trans j)
    apply Axis.push (J.sew C D).left_embedding _ (fun t => (l t).symm) (p.inside _ k d)
    filter_upwards [((isCompact_range (J.sew C D).right_continuous).isClosed.isOpen_compl.mem_nhds a)]
      with z d
    exact ((J.sew C D).sides z).resolve_right d
  have k : x ∉ Set.range D.port := by rintro ⟨z,rfl⟩;exact e (.inr ⟨z,rfl⟩)
  have a : (J.sew C D).right x ∉ Set.range (J.sew C D).left := by
    rintro ⟨y,b⟩
    obtain ⟨z,_,rfl⟩ := (J.sew C D).meet.mp b
    exact k ⟨J.r z,rfl⟩
  have d := (J.sew C D).right_inj ((r _).symm.trans j)
  apply Axis.push (J.sew C D).right_embedding _ (fun t => (r t).symm) (q.inside _ k d)
  filter_upwards [((isCompact_range (J.sew C D).left_continuous).isClosed.isOpen_compl.mem_nhds a)]
    with z d
  exact ((J.sew C D).sides z).resolve_left d

theorem joined_mirror {F : Collar C.port} {G : Collar D.port}
    (a : Symmetric C F) (b : Symmetric D G) (u : AnnulusBand) :
    annular.put F G (Interface.mirror annular_paired u) =
      (horizontal_sum C D).deck (annular.put F G u) :=
  Interface.mirror_put annular_paired a b (attach_match C D).deck_left
    (attach_match C D).deck_right u

theorem joined_symmetry {F : Collar C.port} {G : Collar D.port}
    (a : Symmetric C F) (b : Symmetric D G) : ∃ U, Symmetric (horizontal_sum C D) U := by
  obtain ⟨p,h⟩ := mirror_outside
  have n (v : Torus) : Set.range (annular.put F G) ∈ 𝓝 (outer C D v) := by
    apply annular.near
    obtain ⟨i,z,rfl⟩ := belt_onto v
    cases i
    · exact .inl ⟨_,(outer_left C D z).symm⟩
    exact .inr ⟨_,(outer_right C D z).symm⟩
  let U : Collar (outer C D) := ⟨annular.put F G ∘ p.put,
    (annular.embedding F G).comp p.embed,
    fun t => (congrArg (annular.put F G) (p.wall t)).trans (put_outside F G t),
    fun t => by
      rw [← put_outside F G]
      exact near_comp (annular.embedding F G) (by rw [put_outside];exact n t) (p.near _)⟩
  exact ⟨U,fun z => (congrArg (annular.put F G) (h z)).trans (joined_mirror a b _)⟩

theorem Axial.sum (p : Axial C) (q : Axial D) : Axial (horizontal_sum C D) := by
  obtain ⟨F,a⟩ := p.collar
  obtain ⟨G,b⟩ := q.collar
  refine ⟨joined_symmetry a b,?_⟩
  intro x h j
  by_cases e : annular.Surface C D x
  · obtain ⟨u,t,rfl⟩ := face_onto F G e
    have f := (annular.embedding F G).injective ((joined_mirror a b u).trans j)
    apply Axis.push (annular.embedding F G) (annular.near F G e) (joined_mirror a b)
    apply Axis.pull pattern_embedding (pattern_near t) pattern_mirror
    apply axis_solid _ _ ((pattern_mirror u).symm.trans (congrArg pattern f))
    rintro ⟨v,k⟩
    have d := pattern_embedding.injective ((outside_eq v).trans k)
    exact h ⟨v,(put_outside F G v).symm.trans (congrArg _ d)⟩
  exact Interface.away_fixed p q (attach_match C D).deck_left (attach_match C D).deck_right e j

end Jones.Arborescent.Pillow.Geometry.Charts
