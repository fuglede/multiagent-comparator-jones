import ArborescentTopology.RationalFills

/-!
# Computing each filling order from the actual peripheral map
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Ball
open Jones.Arborescent.Boundary (det)

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {x y : V}

theorem filling_first (h : Profile C.port x) (l : LocalExtension X)
    (k : Profile D.port y) (r : LocalExtension Y) (u : (filling C D).Space) :
    Nonempty (First (filling C D).Space u ≃+ ZMod (x.pair y).natAbs) := by
  have := filling_connected C D
  exact (filling_cyclic h k).first
    ((filling C D).left_continuous.comp C.embedding.continuous)
    (cover_extension (filling_match C D) l r torus_extension) u

theorem filling_unit (h : Profile C.port x) (l : LocalExtension X)
    (k : Profile D.port y) (r : LocalExtension Y) (e : V.UnitVal (x.pair y))
    (u : (filling C D).Space) : Subsingleton (First (filling C D).Space u) := by
  have t := filling_first h l k r u
  have m : (x.pair y).natAbs = 1 := by rcases e with j|j <;> rw [j] <;> rfl
  rw [m] at t
  obtain ⟨f⟩ := t
  exact f.injective.subsingleton

theorem Primitive.dual {d : V} (h : Primitive d) : Primitive d.dual := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,-b,by simpa [V.dual] using t⟩

theorem dual_pair (v d : V) : v.pair d.dual = det d v := by
  simp only [V.pair,V.dual,det];ring

theorem filling_orders (h : Profile C.port x) (l : LocalExtension X) {d : V} (r : Primitive d) :
    ∃ B : Cap d.dual, ∀ u, Nonempty (First (filled C B).Space u ≃+ ZMod (det d x).natAbs) := by
  obtain ⟨B⟩ := r.dual.cap
  refine ⟨B,fun u => ?_⟩
  rw [← dual_pair]
  exact filling_first h l B.profile solid_extension u

theorem primitive_filling (h : Profile C.port x) (l : LocalExtension X) :
    ∃ (d : V) (E : Cap d.dual), det d x = 1 ∧
      (∀ u, Subsingleton (First (filled C E).Space u)) ∧
      IsEmbedding ((filled C E).right ∘ core) ∧
      (Set.range (filled C E).left)ᶜ = (filled C E).right '' (Set.range wall)ᶜ := by
  obtain ⟨d,e⟩ := h.primitive.companion
  have u : V.UnitVal (x.pair d.dual) := .inl ((dual_pair _ _).trans e)
  have f : Primitive d := ⟨x.p,-x.q,by unfold det at e;grind⟩
  obtain ⟨E⟩ := f.dual.cap
  exact ⟨d,E,e,filling_unit h l E.profile solid_extension u,(core_neighborhood C E).1,
    exterior C E⟩

theorem diagram_fillings (a : Diagram) (h : Primitive a.raw.vec) {d : V} (r : Primitive d) :
    ∃ B : Cap d.dual, ∀ u,
      Nonempty (First (filled (Piece.diagram a).cover B).Space u ≃+ ZMod (det d a.raw.vec).natAbs) :=
  filling_orders (diagram_profile a h) (diagram_extension a) r

end Jones.Arborescent.Pillow.Geometry.Periods
