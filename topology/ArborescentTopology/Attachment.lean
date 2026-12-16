import ArborescentTopology.Budget

/-!
# Several attachments on the outer ends of a tangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Redraw

variable {T A B C D J : Set Ball} {n m : ℤ} {q r : ℕ}

theorem collared_attach (a : Collared A) (b : Collared B) (i : Bool) :
    Collared (attach i A B) := by cases i; exact b.sum a; exact a.sum b

theorem relative_attach (a : Relative A B) (b : Relative C D) (i : Bool) :
    Relative (attach i A C) (attach i B D) := by
  cases i
  · exact join_relative b a
  exact join_relative a b

inductive Load (T A : Set Ball) : Set Ball → ℤ → ℕ → Prop
  | start (h : Collared A) : Load T A A 0 0
  | move {B C : Set Ball} {n : ℤ} {q : ℕ} (a : Load T A B n q) (b : Collared C) (e : Relative C B) :
      Load T A C n q
  | tie {B J : Set Ball} {n m : ℤ} {q r : ℕ} (a : Load T A B n q) (j : OneStrand J) (w : Budget T J m r)
      (i : Bool) : Load T A (attach i B J) (n+m) (q+r)

theorem Load.collar (h : Load T A B n q) : Collared A ∧ Collared B := by
  induction h with
  | start c => exact ⟨c,c⟩
  | move _ b _ ih => exact ⟨ih.1,b⟩
  | tie _ j _ i ih => exact ⟨ih.1,collared_attach ih.2 j.1 i⟩

theorem Load.action (h : Load T A B n q) (g : M) (l : V) (d : g.det = 1) :
    Load T (Geometry.action g l A) (Geometry.action g l B) n q := by
  induction h with
  | start c => exact .start (c.marking g l d)
  | move _ b e ih => exact .move ih (b.marking g l d) (action_relative e g l d)
  | tie a j w i ih =>
    obtain ⟨k,t,e⟩ := move_attachment a.collar.2 j i g d l
    exact .move (.tie ih (j.shift t) (w.shift t) k)
      ((collared_attach a.collar.2 j.1 i).marking g l d) e

theorem Load.draw (h : Load T A B n q) (a : Draws A m) : Budget T B (m+n) q := by
  induction h with
  | start b => rw [add_zero]; exact .plain b a
  | move _ b e ih => exact ih.move b e
  | tie _ _ w i ih => rw [← add_assoc]; exact ih.attach w i

theorem Load.basic (h : Load T flat A n q) : Budget T A n q := by
  have a : Draws flat 0 := ⟨.flat,_,rfl,.refl _,rfl⟩
  simpa only [zero_add] using h.draw a

theorem Load.shift (h : Load T flat A n q) (k : V) : Load T flat (Geometry.action M.one k A) n q := by
  have b := h.action M.one k (by decide)
  rwa [shift_flat] at b

theorem distinguished (a : Collared A) (i : Bool) : Budget A (attach i vertical A) 0 1 := by
  refine ⟨collared_attach vertical_collared a i, fun h => (Nat.one_ne_zero h).elim, ?_⟩
  intro _ B m c w
  rw [zero_add]
  cases i
  · exact ⟨B,false,c,w,(SumBall.cycle ..).trans (SumBall.cycle ..)⟩
  exact ⟨B,true,c,w,SumBall.cycle ..⟩

theorem back_action (g : M) (k : V) (d : g.det = 1) (A : Set Ball) :
    action (undoMark ⟨g,k⟩).linearPart (undoMark ⟨g,k⟩).offset (action g k A) = A := by
  rw [Geometry.action, Geometry.action, applyMap_comp]
  change applyMap (onSphere (undoMark ⟨g,k⟩) ∘ onSphere ⟨g,k⟩) A = _
  rw [undone (g := ⟨g,k⟩) d, applyMap_id]

theorem load_cap (a : Collared A) (i : Bool) (z : Budget T (attach i vertical A) n q) :
    Load T vertical (attach i vertical A) n q := by
  obtain ⟨J,k,j,h⟩ := turn_attach a i
  have b := z.word .S k
  change Budget _ (action M.turn k _) (n+(0:ℕ)) q at b
  rw [Nat.cast_zero, add_zero] at b
  have u := b.move j.1 h.symm
  have r : Relative (join flat J) J := by
    have m : Collared (mirror '' J) := j.1.cone reflect (by
      change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
      rw [← corners_lines, reflected_lines]
      rfl)
    have v := (neutral m).coneMap_image reflect
    change Relative (mirror '' (mirror '' J)) (mirror '' join (mirror '' J) flat) at v
    rw [Resolution.mirror_join, mirror_mirror, show mirror '' flat = flat from
      Resolution.mirror_basic false] at v
    exact v.symm
  have l : Load T flat (action M.turn k (attach i vertical A)) n q := by
    have t := Load.tie (Load.start collared_flat) j u true
    rw [zero_add, zero_add] at t
    exact .move t b.collar (h.trans r.symm)
  let g := undoMark ⟨M.turn, k⟩
  have d : g.linearPart.det = 1 := undo_det (g := ⟨M.turn,k⟩) rfl
  have f := l.action g.linearPart g.offset d
  have e : action g.linearPart g.offset flat = vertical :=
    action_slope _ _ ⟨1,0⟩ d
  rw [e, show action g.linearPart g.offset (action M.turn k _) = _ from
    back_action M.turn k (by decide) (attach i vertical A)] at f
  exact f

end Jones.Arborescent.Pillow.Geometry.Insertion
