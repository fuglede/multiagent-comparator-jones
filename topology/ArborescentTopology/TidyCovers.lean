import ArborescentTopology.LargeBoundary

/-!
# An incompressible boundary for every reduced nonrational Conway tangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Raw
open Holonomy (Injects)
open Assembly Jones.Arborescent.Tree

structure Prepared (x : Expr) {A : Set Ball} (U : Piece A) : Prop where
  axial : Axial U.cover
  localExt : LocalExtension U.X
  rational : x.box → Profile U.cover.port x.vec
  injective : Tidy x → ¬ x.box → Injects U.cover.embedding.continuous

variable {A B : Set Ball} {U : Piece A} {D : Piece B} {x y : Expr}

theorem Prepared.independent (p : Prepared x U) (t : Tidy x) (q : x.box → Big x) (i : Bool) :
    Independent (across U.cover i) (around U.cover i) := by
  by_cases h : x.box
  · exact large_independent (p.rational h) (q h) i
  exact injective_independent (p.injective t h) i

theorem Prepared.mark {g : M} (h : g.det = 1) (k : V) (p : Prepared x U)
    (v : y.vec = g.act x.vec) (a : y.box ↔ x.box) (b : Tidy y → Tidy x) :
    Prepared y (U.mark g k h) := by
  refine ⟨p.axial.mark ⟨g,k⟩ h,p.localExt,?_,?_⟩
  · intro j
    rw [v]
    exact (p.rational (a.mp j)).marked _ _ _
  intro t n
  exact (p.injective (b t) (mt a.mpr n)).comp (homeo (rechart ⟨g,k⟩ h).symm)

theorem Prepared.sum (p : Prepared x U) (q : Prepared y D) (k : V) :
    Prepared (.sum x y) ((U.sum D).mark M.one k (by decide)) := by
  have u : Prepared (.sum x y) (U.sum D) := by
    refine ⟨p.axial.sum q.axial,extend_sum (U := U) (Q := D) p.localExt q.localExt,
      fun h => False.elim h,?_⟩
    rintro ⟨i,j,m,n⟩ _
    exact independent_sum p.localExt q.localExt (p.independent i m true) (q.independent j n false)
  exact u.mark (by decide) k (action_one _).symm Iff.rfl id

theorem prepare (a : Placed join x A) : ∃ U : Piece A, Prepared x U := by
  induction x generalizing A with
  | flat =>
    rw [Placed] at a
    subst A
    exact ⟨Piece.horizontal,standard_axial,solid_extension,fun _ => horizontal_profile,
      fun _ h => (h True.intro).elim⟩
  | turn x ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨_,u⟩ := ih b
    exact ⟨_,u.mark (by decide) k rfl Iff.rfl id⟩
  | down x ih | back x ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨_,u⟩ := ih b
    exact ⟨_,u.mark (by decide) k (shift_action _ _).symm Iff.rfl id⟩
  | sum x y ih jh =>
    obtain ⟨k,B,F,b,f,rfl⟩ := a
    obtain ⟨_,u⟩ := ih b
    obtain ⟨_,v⟩ := jh f
    exact ⟨_,u.sum v k⟩

end Jones.Arborescent.Pillow.Geometry.Direct
