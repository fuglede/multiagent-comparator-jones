import ArborescentTopology.Relative
import Proofs.ConwayMoves

/-!
# Rational words give ambiently isotopic tangles at equal slope

Read each rational expression as its actual sequence of quarter turns
and signed disk half twists. Acting on the horizontal arcs pushed into
the three-ball gives a subset of the ball. We construct a boundary-
fixing ambient isotopy to a representative determined by the slope.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ball

open Raw

theorem drawing_realizes (d : M.Drawing) : d.realizes Path.S Path.T (drawn Path.S Path.T d) := by
  refine ⟨rfl, fun v => ?_⟩
  simp only [drawn, M.modTwo, M.Drawing.move, M.Word.move, M.Marking.move, M.plus, add_assoc,
    and_self]

theorem drawing_relative (d : M.Drawing) :
    Relative (mapped ((drawing d).atTime 1)) (slope (d.word.val.act ⟨1, 0⟩)) := by
  have r := drawing_realizes d
  have e : ⇑((drawing d).atTime 0) = onSphere (drawn Path.S Path.T d) :=
    funext (starts_at r)
  have f := (mapped_relative (drawing d) (fun _ hp => drawing_marked d hp)).symm
  rw [e, mapped_affine _ d.word.unimodular] at f
  exact f

def read : (x : Expr) → x.box → M.Word
  | .flat, _ => .empty
  | .turn x, h => .cat .S (read x h)
  | .down x, h => .cat .T (read x h)
  | .back x, h => .cat (.rev .T) (read x h)
  | .sum _ _, h => False.elim h

theorem read_word (x : Expr) (h : x.box) : applyWord (read x h) false .flat = x := by
  induction x with
  | flat => rfl
  | sum => exact False.elim h
  | turn x ih => exact congrArg Expr.turn (ih h)
  | down x ih => exact congrArg Expr.down (ih h)
  | back x ih => exact congrArg Expr.back (ih h)

theorem read_vec (x : Expr) (h : x.box) : (read x h).val.act ⟨1, 0⟩ = x.vec := by
  have f := (word (read x h) false .flat).1
  rw [read_word] at f
  exact f.symm

def rational (x : Expr) (h : x.box) : Set Ball :=
  mapped (Path.act periods 1 (read x h) false)

theorem plain (w : M.Word) :
    ⇑((drawing ⟨w, (false, false)⟩).atTime 1) = Path.act periods 1 w false := by
  have e (p : Boundary) : onSphere ⟨M.one, M.translation (false, false)⟩ p = p := by
    induction p using Quot.inductionOn with
    | _ y =>
      change proj (affine _ y) = proj y
      simp [affine, shift, linear, M.one, M.translation, M.bit]
  funext p
  exact e (Path.act periods 1 w false p)

theorem rational_slope (x : Expr) (h : x.box) : Relative (rational x h) (slope x.vec) := by
  have t := drawing_relative ⟨read x h, (false, false)⟩
  rw [plain] at t
  exact (read_vec x h) ▸ t

theorem equal_slope {x y : Expr} (hx : x.box) (hy : y.box) (e : V.Projective x.vec y.vec) :
    Relative (rational x hx) (rational y hy) := by
  have h := rational_slope x hx
  rw [slope_sign e] at h
  exact h.trans (rational_slope y hy).symm

theorem move_relative {x y : Expr} (hx : x.box) (hy : y.box) (e : Moves.Move x y) :
    Relative (rational x hx) (rational y hy) := equal_slope hx hy e.slope

end Jones.Arborescent.Pillow.Geometry.Ball
