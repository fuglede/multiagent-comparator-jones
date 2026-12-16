import Proofs.ConwayRawCrossing

/-!
Elementary word moves for rational boxes. No test on the slope,
determinant, polynomial or curvature is a move. The half-turn and
braid rules are used on rational subwords only.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Moves

def step : Bool → Expr → Expr
  | false, x => .down x
  | true, x => .back x

abbrev O := Expr.flat
abbrev Vt := Expr.turn O

inductive Move : Expr → Expr → Prop
  | same {x} : Move x x
  | sym {x y} : Move x y → Move y x
  | trans {x y z} : Move x y → Move y z → Move x z
  | turn {x y} : Move x y → Move (.turn x) (.turn y)
  | twist {x y} (b : Bool) : Move x y → Move (step b x) (step b y)
  | cancel (b : Bool) (x : Expr) : Move (step b (step (!b) x)) x
  | curl (b : Bool) : Move (step b Vt) Vt
  | half {x : Expr} : x.box → Move (.turn (.turn x)) x
  | braid (b : Bool) {x : Expr} : x.box →
      Move (step b (.turn (step b x))) (.turn (step (!b) (.turn x)))

/-- Each Run ends in a twist. After a turn the allowed twist sign
switches. Both signs and both kinds of run are included. -/
inductive Run : Bool → Expr → Prop
  | start (b : Bool) : Run b (step b O)
  | more {b x} : Run b x → Run b (step b x)
  | lift {b x} : Run (!b) x → Run b (step b (.turn x))

inductive Normal : Expr → Prop
  | zero : Normal O
  | inf : Normal Vt
  | dir {b x} : Run b x → Normal x
  | inv {b x} : Run b x → Normal (.turn x)

variable {x y z : Expr} {b : Bool}

theorem box_step (h : x.box) (b : Bool) : (step b x).box := by cases b <;> exact h

theorem Run.box (h : Run b x) : x.box := by
  induction h with
  | start b => exact box_step (x:=O) trivial b
  | more _ i => exact box_step i _
  | lift _ i => exact box_step (x:=.turn _) i _

theorem Run.signs (h : Run b x) :
    (if b then x.vec.p < 0 ∧ 0 < x.vec.q ∨ x.vec.q < 0 ∧ 0 < x.vec.p
     else 0 < x.vec.p ∧ 0 < x.vec.q ∨ x.vec.q < 0 ∧ x.vec.p < 0) := by
  induction h with
  | start b => cases b <;> decide
  | @more b x r i | @lift b x r i =>
    cases b <;> simp [step,Expr.vec,V.shift,M.act,M.turn] at i ⊢ <;> omega

theorem Run.nonzero (h : Run b x) : x.vec.p ≠ 0 ∧ x.vec.q ≠ 0 := by
  have t := h.signs
  split at t <;> omega

theorem rotate (h : Normal x) : ∃ y, Move (.turn x) y ∧ Normal y := by
  cases h with
  | zero => exact ⟨_,.same,.inf⟩
  | inf => exact ⟨_,.half trivial,.zero⟩
  | dir r => exact ⟨_,.same,.inv r⟩
  | inv r => exact ⟨_,.half r.box,.dir r⟩

theorem remove (h : Run b x) : ∃ y, Move (step (!b) x) y ∧ Normal y := by
  have cancel' (b : Bool) (z : Expr) : Move (step (!b) (step b z)) z := by
    simpa using Move.cancel (!b) z
  cases h with
  | start b => exact ⟨_,cancel' _ _,.zero⟩
  | more r => exact ⟨_,cancel' _ _,.dir r⟩
  | lift r => exact ⟨_,cancel' _ _,.inv r⟩

theorem across (h : Run b x) : ∃ y, Move (step b (.turn x)) y ∧ Normal y := by
  cases h with
  | start b =>
    have e := Move.braid b (x:=O) trivial
    exact ⟨_,e.trans ((Move.curl (!b)).turn.trans (.half trivial)),.zero⟩
  | @more b x r =>
    have t : Run (!b) (step (!b) (.turn x)) := .lift (by simpa using r)
    exact ⟨_,Move.braid b r.box,.inv t⟩
  | @lift b x r =>
    have t := Move.braid b (x:=.turn x) r.box
    exact ⟨_,t.trans ((Move.twist (!b) (.half r.box)).turn),.inv (.more r)⟩

theorem twist (h : Normal x) (b : Bool) : ∃ y, Move (step b x) y ∧ Normal y := by
  cases h with
  | zero => exact ⟨_,.same,.dir (.start b)⟩
  | inf => exact ⟨_,.curl b,.inf⟩
  | @dir c d r =>
    by_cases g : b = c
    · subst b; exact ⟨_,.same,.dir (.more r)⟩
    rw [show b = !c by cases b <;> cases c <;> simp_all]
    exact remove r
  | @inv c d r =>
    by_cases g : b = c
    · subst b; exact across r
    have e : (!b) = c := by cases b <;> cases c <;> simp_all
    exact ⟨_,.same,.dir (.lift (by rw [e]; exact r))⟩

theorem normalize (h : x.box) : ∃ y, Move x y ∧ Normal y := by
  induction x with
  | flat => exact ⟨_,.same,.zero⟩
  | sum _ _ _ _ => exact False.elim h
  | turn x i =>
    obtain ⟨_,u,w⟩ := i h
    obtain ⟨_,p,r⟩ := rotate w
    exact ⟨_,u.turn.trans p,r⟩
  | down x i =>
    obtain ⟨_,u,w⟩ := i h
    obtain ⟨_,p,r⟩ := twist w false
    exact ⟨_,(u.twist false).trans p,r⟩
  | back x i =>
    obtain ⟨_,u,w⟩ := i h
    obtain ⟨_,p,r⟩ := twist w true
    exact ⟨_,(u.twist true).trans p,r⟩

theorem Move.slope (h : Move x y) : V.Projective x.vec y.vec := by
  induction h with
  | same => exact .inl rfl
  | sym _ i => exact rev i
  | trans _ _ i j => exact chain i j
  | turn _ i => exact carries M.turn i
  | twist b _ i =>
    cases b
    · exact i.shift_both 1
    · exact i.shift_both (-1)
  | curl b => cases b <;> left <;> rfl
  | cancel b x =>
    cases b <;> left <;> apply V.eq <;> simp [step,Expr.vec,V.shift] <;> omega
  | half _ => right; apply V.eq <;> simp [Expr.vec,M.act,M.turn,V.sign]
  | braid b _ =>
    cases b
    · right; apply V.eq <;> simp [step,Expr.vec,M.act,M.turn,V.shift,V.sign] <;> omega
    · left; apply V.eq <;> simp [step,Expr.vec,M.act,M.turn,V.shift] <;> omega

theorem axes (h : x.box) : (x.vec.p = 0 → Move x O) ∧ (x.vec.q = 0 → Move x Vt) := by
  obtain ⟨y,e,w⟩ := normalize h
  have t := e.slope
  have m : (x.vec.p = 0 → y.vec.p = 0) ∧ (x.vec.q = 0 → y.vec.q = 0) := by
    rcases t with p|p <;> rw [p] <;> simp [V.sign]
  cases w with
  | zero =>
    exact ⟨fun _ => e,fun p => False.elim (by have := m.2 p; contradiction)⟩
  | inf =>
    exact ⟨fun p => False.elim (by have := m.1 p; contradiction),fun _ => e⟩
  | dir u =>
    exact ⟨fun p => False.elim (u.nonzero.1 (m.1 p)),fun p => False.elim (u.nonzero.2 (m.2 p))⟩
  | inv u =>
    constructor
    · intro k; exfalso
      apply u.nonzero.2
      have j := m.1 k
      simpa [Expr.vec,M.act,M.turn] using j
    · intro k; exfalso
      apply u.nonzero.1
      have j := m.2 k
      simpa [Expr.vec,M.act,M.turn] using j

end Moves
end Jones.Arborescent.Raw
