import ArborescentTopology.SumProfile

/-!
# Primitive boundary columns for embedded diagrams and marked placements
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Raw Ball SumBall

variable {A B : Set Ball} {U : Piece A} {x : V}

theorem Profile.move (p : Profile U.cover.port x) (h : Relative A B) :
    Profile (U.move h).cover.port x := by
  change Profile (U.cover.relative h).choose.port x
  rwa [(U.cover.relative h).choose_spec]

theorem Profile.marked (p : Profile U.cover.port x) (m : M) (k : V) (h : m.det = 1) :
    Profile (U.mark m k h).cover.port (m.act x) :=
  p.mark ⟨m,k⟩ h

theorem action_one (v : V) : M.one.act v = v := by
  apply V.eq <;> simp [M.act,M.one]

theorem Profile.translate (p : Profile U.cover.port x) (k : V) :
    Profile (U.mark M.one k (by decide)).cover.port x := by
  have t := p.marked M.one k (by decide)
  rwa [action_one] at t

theorem horizontal_profile : Profile Piece.horizontal.cover.port ⟨1,0⟩ := standard_profile

theorem diagram_profile (d : Diagram) (h : Primitive d.raw.vec) :
    Profile (Piece.diagram d).cover.port d.raw.vec := by
  induction d with
  | horizontal => exact horizontal_profile
  | vertical =>
    exact (horizontal_profile.marked M.turn ⟨0,0⟩ (by decide)).move Piece.vertical_step
  | tile b =>
    have t := (horizontal_profile.marked _ ⟨0,0⟩ (Redraw.twist_det (exponent b))).move
      (single_crossing b)
    cases b <;> exact t
  | turn d ih =>
    exact (ih (Primitive.of_mark (m := M.turn) h)).marked M.turn ⟨0,1⟩ (by decide)
  | translate k d ih => exact (ih h).translate k
  | sum d e ih jh =>
    have u : Primitive (d.raw.vec.sum e.raw.vec) := h
    exact (ih u.parts.1).sum (jh u.parts.2.1) u

theorem placed_profile {e : Expr} (a : Placed join e A) (h : Primitive e.vec) :
    ∃ C : Piece A, Profile C.cover.port e.vec := by
  induction e generalizing A with
  | flat =>
    rw [Placed] at a
    subst A
    exact ⟨_,horizontal_profile⟩
  | turn d ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨C,p⟩ := ih b (Primitive.of_mark (m := M.turn) h)
    exact ⟨_,p.marked M.turn k (by decide)⟩
  | down d ih | back d ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    have e (i : ℤ) : (M.twist i).act d.vec = d.vec.shift i := by
      apply V.eq <;> simp [M.act,M.twist,V.shift,_root_.add_comm]
    rw [Expr.vec,← e] at h ⊢
    obtain ⟨C,p⟩ := ih b (Primitive.of_mark h)
    exact ⟨_,p.marked _ k (by decide)⟩
  | sum d e ih jh =>
    obtain ⟨k,B,F,b,f,rfl⟩ := a
    have u : Primitive (d.vec.sum e.vec) := h
    obtain ⟨C,p⟩ := ih b u.parts.1
    obtain ⟨D,q⟩ := jh f u.parts.2.1
    have w : Profile (C.sum D).cover.port (d.vec.sum e.vec) := p.sum q u
    exact ⟨_,w.translate k⟩

end Jones.Arborescent.Pillow.Geometry.Periods
