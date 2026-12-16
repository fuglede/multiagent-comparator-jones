import ArborescentTopology.SpliceFrames

/-!
# The meridian–longitude exchange on the actual torus of a determinant-one cut
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Jones.Arborescent.Boundary (vec)
attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {x y : V}
variable {P : Ports Torus X Y}

def Identifies (P : Ports Torus X Y) (C : TangleCover X A) (D : TangleCover Y B)
    (g : M.Marking) := ∀ a b, P.left a = P.right b ↔
      ∃ u, a = C.port (lift g u) ∧ b = D.port u

theorem marked_identification (C : TangleCover X A) (D : TangleCover Y B)
    (g : M.Marking) (t : g.linearPart.det = 1) :
    Identifies (filling C (D.marked g t)) C D (across g) := by
  intro a b
  constructor
  · intro j
    obtain ⟨z,rfl,rfl⟩ := (filling C (D.marked g t)).meet.mp j
    let u := (rechart g t).symm (seam z)
    refine ⟨u,?_,rfl⟩
    change C.port z = _
    have v : lift (across g) u = seam (rechart g t u) := (lift_comp reflection g u).symm
    rw [v,show rechart g t u = seam z from (rechart g t).apply_symm_apply _]
    exact congrArg C.port (seam.symm_apply_apply z).symm
  rintro ⟨u,rfl,rfl⟩
  exact splice_seam C D g t u

theorem plain_identification (C : TangleCover X A) (D : TangleCover Y B) :
    Identifies (filling C D) C D (across ⟨M.one,⟨0,0⟩⟩) := by
  have e (u : Torus) : lift (across ⟨M.one,⟨0,0⟩⟩) u = seam u := by
    rw [across,← lift_comp,lift_id];rfl
  intro a b
  rw [Ports.meet]
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨seam u,congrArg C.port ((e _).trans (seam.symm_apply_apply u)).symm,rfl⟩
  rintro ⟨u,rfl,rfl⟩
  exact ⟨seam u,congrArg C.port (e u),congrArg D.port (seam.symm_apply_apply u).symm⟩

/-- Two capped exteriors and a gluing that interchanges their
meridian and longitude classes, with the entire equivalence relation
along the sewn torus specified. -/
def Spliced (P : Ports Torus X Y) (C : TangleCover X A) (D : TangleCover Y B) :=
  ∃ (m x n y : V) (g : M.Marking),
    Framing C m x ∧ Framing D n y ∧ Identifies P C D g ∧
    ∀ z a b, HEq (induced (lift_continuous g) (wrap z) (cycle z (vec n y a b)))
      (cycle (affine g z) (vec m x b a))

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem positive_splice (h : Profile C.port x) (l : LocalExtension X)
    (k : Profile D.port y) (r : LocalExtension Y) (g : M.Marking)
    (t : g.linearPart.det = 1) (j : Identifies P C D (across g))
    (p : x.pair (g.linearPart.act y) = 1) : Spliced P C D := by
  obtain ⟨a,b,c⟩ := swap_basis g t p
  refine ⟨_,_,_,_,_,h.frame l a,k.reverse.frame r b,j,?_⟩
  intro z u v
  rw [← c]
  exact chart_image (across g) z _

theorem splice (h : Profile C.port x) (l : LocalExtension X)
    (k : Profile D.port y) (r : LocalExtension Y) (g : M.Marking)
    (t : g.linearPart.det = 1) (j : Identifies P C D (across g))
    (p : V.UnitVal (x.pair (g.linearPart.act y))) : Spliced P C D := by
  rcases p with a|a
  · exact positive_splice h l k r g t j a
  exact positive_splice h.reverse l k r g t j (by
    simp only [V.pair,V.sign] at a ⊢
    grind)

theorem marked_splice (h : Profile C.port x) (l : LocalExtension X)
    (k : Profile D.port y) (r : LocalExtension Y) (g : M.Marking)
    (t : g.linearPart.det = 1) (p : V.UnitVal (x.pair (g.linearPart.act y))) :
    Spliced (filling C (D.marked g t)) C D ∧
      ∀ u, Subsingleton (First (filling C (D.marked g t)).Space u) :=
  ⟨splice h l k r g t (marked_identification C D g t) p,
   filling_unit h l (D := D.marked g t) (k.mark g t) r p⟩

theorem cover_splice {K : Set Three.RoundThree} (Q : Diagram.Presentation K)
    (h : IsConnected K) (u : V.UnitVal (Raw.Laurent.value Q.coefficients)) :
    Spliced (closure Q) (Piece.diagram Q.left).cover (Piece.diagram Q.right).cover := by
  obtain ⟨a,b⟩ := unit_columns Q h u
  have j := Diagram.oriented_represents _ _ (Q.single h)
  have e := (Q.left.raw.atVec.unit Q.right.raw.atVec).mp (j.det u)
  exact splice (diagram_profile Q.left a) (diagram_extension Q.left)
    (diagram_profile Q.right b) (diagram_extension Q.right) _ (by decide)
    (plain_identification _ _) (by simpa only [action_one] using e)

end Jones.Arborescent.Pillow.Geometry.Periods
