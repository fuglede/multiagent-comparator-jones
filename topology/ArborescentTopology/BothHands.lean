import ArborescentTopology.LevelTrace

/-!
# Actual trefoil exteriors and a tensor calculation for all four pairs of hands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Examples Assembly Jones.Arborescent.Tree
open Jones.TL₂.SecondOrder

theorem rotated_hand (b : Bool) :
    let y := turn3 (hand b)
    Tidy y ∧ ¬ y.box ∧ y.vec = ⟨0,1⟩ ∧ Index y.col 1 ∧ Phase (pair y.col H) := by
  dsimp only
  refine ⟨(Examples.single b).regular,(Examples.single b).node,?_,?_,?_⟩
  · cases b <;> decide +kernel
  · cases b <;> unfold Index <;> decide +kernel
  cases b <;> unfold Phase <;> decide +kernel

theorem hands_trace (b c : Bool) (ρ : Marks) :
    ∃ z, ∃ d : Picture z, Trace ρ (hand b) (turn3 (hand c)) d ∧ LMO.connected z = 1 := by
  let x := hand b
  let y := turn3 (hand c)
  have p := Examples.single b
  obtain ⟨r,s,e,l,v⟩ := rotated_hand c
  have t : Matches y.col «I» := by
    have j := y.atVec
    rw [show y.vec = _ from e] at j
    exact ⟨j.1,j.2⟩
  have h : Det x.col y.col := p.matchH.flip.det t.flip (by unfold Det; decide +kernel)
  obtain ⟨_,u,o,P,a,X,G,j,k⟩ := produce x (Raw.side ρ false) p.regular rationalI
    (t.atCol y.atVec) ((Matches.same _).det t h)
  obtain ⟨_,w,f,Q,d,Y,F,i,m⟩ := produce y (Raw.side ρ true) r rationalH
    (p.matchH.atCol x.atVec) ((Matches.same _).det p.matchH h.symm)
  have L := quiet P (k.trans p.flat.2)
  have R := quiet Q (m.trans v.2)
  have J := same_index j p.index
  have B := same_index i l
  cases o with
  | none => exact (p.node (X rfl)).elim
  | some A =>
    cases f with
    | none => exact (s (Y rfl)).elim
    | some C =>
      obtain ⟨edge,i',j'⟩ := G.edge F (ρ [])
      let W := Picture.split P edge Q
      refine ⟨_,W,.edge a d i' j',?_⟩
      rw [LMO.connected_eq (W.draw ⟨0,0⟩ ⟨0,0⟩).1.valid]
      simp [Jones.Arborescent.Tree.Presentation.score,Branch.close,Score.add,Score.paths,L,R,J,B]

open Alexander Graph

theorem other_exterior (c : Bool) :
    let x := turn3 (hand c)
    Profile (piece x).cover.port ⟨0,1⟩ ∧ HasCoefficient (piece x).X 1 ∧
    ∃ F : Realization (piece x).cover.port horizontalChart, TorusKnot F.knot 2 3 := by
  let x := turn3 (hand c)
  obtain ⟨_,_,u,_,t⟩ := rotated_hand c
  have a : Primitive x.vec := by rw [show x.vec = _ from u]; exact ⟨0,1,rfl⟩
  have k := (profile a).1
  rw [show x.vec = _ from u] at k
  obtain ⟨_,_,r,_⟩ := left_data (Examples.single c)
  rw [Int.cast_one] at r
  obtain ⟨_,v,_,⟨f⟩⟩ := round_filling (x := x) (y := .flat) t (by exact True.intro)
    horizontalMark (by decide) (by decide)
  obtain ⟨E⟩ := realize_filling v f
  obtain ⟨F,j⟩ := partner_core (hand c) E
  refine ⟨k,r,E,?_⟩
  exact j ▸ trefoil c F

theorem two_trefoils {W : Type} [TopologicalSpace W] (b c : Bool)
    (e : (twoHands b c).Space ≃ₜ W) : TrefoilSplice W 1 := by
  obtain ⟨_,u,i,⟨E⟩⟩ := left_data (Examples.single b)
  obtain ⟨v,j,F,k⟩ := other_exterior c
  rw [Int.cast_one] at i
  let P := twoHands b c
  refine ⟨_,_,_,_,_,_,E,F,e ∘ P.left,e ∘ P.right,.one (trefoil _ E),k,u,v,?_,j,
    ⟨e.isEmbedding.comp P.left_embedding,e.isEmbedding.comp P.right_embedding,?_⟩,?_⟩
  · rw [Nat.cast_one]
    exact i
  · intro x y
    exact e.injective.eq_iff.trans P.meet
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rcases P.sides x with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Direct
