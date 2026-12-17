import ArborescentTopology.PuncturedKnot

/-!
# Recover each summand by gluing a ball along the annulus and two end disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {i : Torus → X}
    {A : Set Ball}

def chunk (C : TangleCover X A) (b : Bool) : Ports Tube X Block :=
  ⟨C.port ∘ belt b,side,C.embedding.comp (belt_embedding _),side_embedding⟩

def sidePoint (v : Tube) : Shell := ⟨side v,side_skin v⟩

structure Retains (P : Punctured W) (i : Torus → X) (b : Bool)
    (u : X → W) (w : Block → W) : Prop where
  joint : Joint (i ∘ belt b) side u w
  spans : Spans u w
  arc : ∀ s, P.strand s = w (axis s)
  lateral : ∀ v, P.edge (sidePoint v) = u (i (belt (!b) v))
  ends : ∀ z, EndPoint z.val.2 → P.edge z = w z.val

variable {E : Realization i verticalChart} {b : Bool}
    {u : X → W} {w : Block → W} {f : W → RoundThree}

omit [TopologicalSpace W] in
theorem hits_ball (d : Spans u w)
    (a : ∀ x, f (u x) = E.outside x) (t : ∀ z, f (w z) = E.ball b z) (z : Block) :
    E.ball (!b) z ∈ Set.range f ↔ Skin z := by
  constructor
  · rintro ⟨p,h⟩
    rcases d p with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [a,(E.ball_joint (!b)).meet] at h
      obtain ⟨v,_,rfl⟩ := h
      exact side_skin v
    rw [t,E.meet_balls] at h
    exact .inr (h.1 ▸ h.2)
  intro k
  rcases skin_cases k with ⟨v,rfl⟩|e
  · exact ⟨_,(a _).trans (E.join_ball _ _)⟩
  exact ⟨_,(t z).trans ((E.meet_balls _ _ _).mpr ⟨rfl,e⟩)⟩

theorem restore (j : Joint (i ∘ belt b) side u w) (d : Spans u w) (m : IsEmbedding f)
    (a : ∀ x, f (u x) = E.outside x) (t : ∀ z, f (w z) = E.ball b z) :
    ∃ P : Punctured W, Retains P i b u w ∧ Restores P E.knot := by
  have k (z : Shell) : ∃ p, f p = E.ball (!b) z.val := (hits_ball d a t _).mpr z.prop
  choose edge r using k
  have s : IsEmbedding edge := by
    have y : IsEmbedding (f ∘ edge) := by
      rw [show f ∘ edge = E.ball (!b) ∘ Subtype.val from funext r]
      exact (E.ball_embedding _).comp IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp (m.continuous_iff.mpr y.continuous) m.continuous y
  have l (z : Shell) (s : I) : edge z = (w ∘ axis) s ↔ z.val = axis s := by
    rw [← m.injective.eq_iff,r,Function.comp_apply,t,eq_comm,E.meet_balls,eq_comm (a := z.val)]
    exact ⟨And.left,fun h => ⟨h,(axis_skin s).mp (h ▸ z.prop)⟩⟩
  let P : Punctured W := ⟨edge,s,_,j.right.comp axis_embedding,l⟩
  refine ⟨P,⟨j,d,fun _ => rfl,?_,?_⟩,f,E.ball (!b),⟨m,E.ball_embedding _,?_⟩,?_,?_⟩
  · intro v
    exact m.injective ((r (sidePoint v)).trans ((a _).trans (E.join_ball _ _)).symm)
  · intro z h
    exact m.injective ((r z).trans ((t z.val).trans
      ((E.meet_balls _ _ _).mpr ⟨rfl,h⟩)).symm)
  · intro p z
    constructor
    · intro h
      let v : Shell := ⟨z,(hits_ball d a t z).mp ⟨p,h⟩⟩
      exact ⟨v,m.injective (h.trans (r v).symm),rfl⟩
    rintro ⟨z,rfl,rfl⟩
    exact r z
  · intro p
    rcases E.covers p with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨_,a x⟩
    rcases slab_span b y with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact .inl ⟨_,t z⟩
    exact .inr ⟨z,rfl⟩
  have g : f ∘ P.strand = E.ball b ∘ axis := funext fun s => t _
  rw [g,E.arc_pair b]

theorem puncture [CompactSpace X] [T2Space X] {C : TangleCover X A}
    (E : Realization C.port verticalChart) (b : Bool) :
    let H := chunk C b
    ∃ P : Punctured H.Space, Retains P C.port b H.left H.right ∧ Restores P E.knot := by
  let H := chunk C b
  have j := ports H
  obtain ⟨_,m,a,t⟩ := j.map (E.ball_joint b) H.sides
  exact restore j H.sides m a t

end Jones.Arborescent.Pillow.Geometry.Direct
