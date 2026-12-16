import ArborescentTopology.Swap
import ArborescentTopology.RationalClosure

/-!
# Keeping translations when the root moves

The bracket and vector of an expression forget integral offsets. Here
we retain every choice, including the offset of a sum at its outgoing
boundary. All rational choices give the same slope representative.
The results in this file hold for every fixed operation on two
subsets of the ball. They use no associativity or commutativity of
that operation and do not yet handle the cyclic move at a sum.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Raw Raw.Moves Ball

abbrev Addition := Set Ball → Set Ball → Set Ball

def action (g : M) (k : V) (A : Set Ball) := applyMap (onSphere ⟨g, k⟩) A

theorem action_comp (g h : M) (k l : V) (A : Set Ball) :
    action g k (action h l A) = action (g.mul h) (M.plus (g.act l) k) A := by
  rw [action, action, applyMap_comp, ← affine_comp]
  rfl

theorem action_id (A : Set Ball) : action M.one ⟨0, 0⟩ A = A := by
  change applyMap (lin M.one) A = _
  rw [lin_one, applyMap_id]

theorem action_slope (g : M) (k v : V) (h : g.det = 1) :
    action g k (slope v) = slope (g.act v) := applyMap_affine _ h _

def Placed (join : Addition) : Expr → Set Ball → Prop
  | .flat, A => A = slope ⟨1, 0⟩
  | .turn x, A => ∃ k B, Placed join x B ∧ A = action M.turn k B
  | .down x, A => ∃ k B, Placed join x B ∧ A = action (M.twist 1) k B
  | .back x, A => ∃ k B, Placed join x B ∧ A = action (M.twist (-1)) k B
  | .sum x y, A => ∃ k B C, Placed join x B ∧ Placed join y C ∧ A = action M.one k (join B C)

namespace Placed

variable {join : Addition} {x y : Expr} {A : Set Ball}

theorem exists_input (join : Addition) (x : Expr) : ∃ A, Placed join x A := by
  induction x with
  | flat => exact ⟨_, rfl⟩
  | turn _ h | down _ h | back _ h =>
    obtain ⟨B, b⟩ := h
    exact ⟨_, ⟨⟨0, 0⟩, B, b, rfl⟩⟩
  | sum _ _ h g =>
    obtain ⟨B, b⟩ := h
    obtain ⟨C, c⟩ := g
    exact ⟨_, ⟨⟨0, 0⟩, B, C, b, c, rfl⟩⟩

private theorem left_id (g : M) : M.one.mul g = g := by simp [M.mul, M.one]

theorem translate (a : Placed join x A) (k : V) : Placed join x (action M.one k A) := by
  cases x with
  | flat =>
    rw [Placed] at a ⊢
    rw [a, action_slope _ _ _ (by decide)]
    rfl
  | turn x | down x | back x =>
    obtain ⟨j, B, b, rfl⟩ := a
    rw [action_comp, left_id]
    exact ⟨_, B, b, rfl⟩
  | sum x y =>
    obtain ⟨j, B, C, b, c, rfl⟩ := a
    rw [action_comp, left_id]
    exact ⟨_, B, C, b, c, rfl⟩

theorem rational_eq (a : Placed join x A) (h : x.box) : A = slope x.vec := by
  induction x generalizing A with
  | flat => exact a
  | sum => exact False.elim h
  | turn x ih =>
    obtain ⟨k, B, b, rfl⟩ := a
    rw [ih b h, action_slope _ _ _ (by decide)]
    rfl
  | down x ih | back x ih =>
    obtain ⟨k, B, b, rfl⟩ := a
    rw [ih b h, action_slope _ _ _ (by decide)]
    simp [Expr.vec, M.act, M.twist, V.shift, Int.add_comm]

theorem rational_iff (h : x.box) : Placed join x A ↔ A = slope x.vec := by
  refine ⟨fun a => a.rational_eq h, ?_⟩
  intro e
  obtain ⟨B, b⟩ := exists_input join x
  rwa [e, ← b.rational_eq h]

def twistMatrix (b : Bool) := if b then M.twist (-1) else M.twist 1

theorem step_iff (b : Bool) :
    Placed join (step b x) A ↔ ∃ k B, Placed join x B ∧ A = action (twistMatrix b) k B := by
  cases b <;> rfl

theorem cancel_iff (b : Bool) : Placed join (step b (step (!b) x)) A ↔ Placed join x A := by
  have e : (twistMatrix b).mul (twistMatrix (!b)) = M.one := by cases b <;> rfl
  rw [step_iff]
  constructor
  · rintro ⟨k, B, h, rfl⟩
    obtain ⟨l, C, j, rfl⟩ := (step_iff _).mp h
    rw [action_comp, e]
    exact j.translate _
  · intro a
    refine ⟨⟨0, 0⟩, _, (step_iff _).mpr ⟨⟨0, 0⟩, _, a, rfl⟩, ?_⟩
    rw [action_comp, e]
    cases b <;> exact (action_id A).symm

theorem move_iff (m : Move x y) : Placed join x A ↔ Placed join y A := by
  induction m generalizing A with
  | same => rfl
  | sym _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | turn _ i => simp only [Placed, i]
  | twist b _ i => simp only [step_iff, i]
  | cancel b => exact cancel_iff b
  | curl b =>
    have h : (step b Vt).box := box_step (x := Vt) trivial b
    rw [rational_iff h, rational_iff (x := Vt) trivial, slope_sign (Move.curl b).slope]
  | @half x h =>
    rw [rational_iff (x := x.turn.turn) h, rational_iff h, slope_sign (Move.half h).slope]
  | @braid b x h =>
    have l := box_step (x := (step b x).turn) (box_step h b) b
    have r : (step (!b) x.turn).turn.box := box_step (x := x.turn) h (!b)
    rw [rational_iff l, rational_iff r, slope_sign (Move.braid b h).slope]

end Placed

namespace Three

open Placed

def AllClosures (join : Addition) (x y : Expr) : Prop :=
  ∀ A B, Placed join x A → Placed join y B → Unknotted (round '' numerator A B)

variable {join : Addition} {x y z : Expr}

theorem AllClosures.swap (h : AllClosures join x y) : AllClosures join y x := by
  intro A B a b
  exact ((numerator_swap A B).transport round).trans (h B A b a)

theorem AllClosures.cap (m : Move y z) (h : AllClosures join x z) : AllClosures join x y :=
  fun A B a b => h A B a ((move_iff m).mp b)

theorem AllClosures.turn (h : AllClosures join x y.turn) : AllClosures join x.turn y := by
  rintro A B ⟨k, C, c, rfl⟩ b
  have t := transfer C B ⟨M.turn, k⟩ (by change M.turn.det = 1; decide)
  let g := opposite ⟨M.turn, k⟩
  have d : g.linearPart = M.turn := (opposite_part _).trans (by rfl)
  have f : Placed join y.turn (applyMap (onSphere g) B) := by
    refine ⟨g.offset, B, b, ?_⟩
    rw [action, ← d]
  exact (t.transport round).trans (h C _ c f)

theorem AllClosures.twist (b : Bool) (h : AllClosures join x (step b y)) :
    AllClosures join (step b x) y := by
  intro A B a k
  obtain ⟨l, C, c, rfl⟩ := (step_iff b).mp a
  let g := opposite ⟨twistMatrix b, l⟩
  have d : g.linearPart = twistMatrix b := (opposite_part _).trans (by cases b <;> rfl)
  have f : Placed join (step b y) (applyMap (onSphere g) B) := by
    refine (step_iff b).mpr ⟨g.offset, B, k, ?_⟩
    rw [action, ← d]
  have dt : (twistMatrix b).det = 1 := by cases b <;> decide
  exact ((transfer C B ⟨twistMatrix b, l⟩ dt).transport round).trans (h C _ c f)

theorem all_rational (join : Addition) (a : x.box) (b : y.box)
    (h : V.UnitVal (x.vec.pair y.vec)) : AllClosures join x y := by
  intro A B k l
  rw [k.rational_eq a, l.rational_eq b, numerator, reflected_slope]
  exact ((unit_link h).transport round).trans round_reference

end Three
end Jones.Arborescent.Pillow.Geometry
