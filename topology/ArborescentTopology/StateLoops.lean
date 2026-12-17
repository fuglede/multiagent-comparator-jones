import ArborescentTopology.CircleWeights

/-!
# Smoothing circuits and binary labels in an arbitrary knot projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch CircuitOrder

namespace Bracket

variable {n : ℕ} {π : Equiv.Perm (Visit n)} {s t : Fin n → Bool}

/-- The state value true pairs incoming edges with the opposite
outgoing edges. False pairs the two incoming and the two outgoing edges. -/
inductive Turn (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) : Visit n → Visit n → Prop
  | along (i : Fin n) (b : Bool) (h : s i = true) : Turn π s (π.symm (i,b)) (i,!b)
  | before (i : Fin n) (h : s i = false) : Turn π s (π.symm (i,false)) (π.symm (i,true))
  | after (i : Fin n) (h : s i = false) : Turn π s (i,false) (i,true)

abbrev Circuit (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) := Quot (Turn π s)

def loops (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) := Nat.card (Circuit π s)

theorem loops_pos (k : 0 < n) (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) :
    0 < loops π s := by
  let : Nonempty (Circuit π s) := ⟨Quot.mk _ (⟨0,k⟩,false)⟩
  exact Nat.card_pos

abbrev Read (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) := Circuit π s → Bool

def edge (x : Read π s) : Visit n → Bool := x ∘ Quot.mk _

theorem edge_inj : Function.Injective (edge (π := π) (s := s)) :=
  fun _ _ h => funext fun a => by
    obtain ⟨v,rfl⟩ := Quot.exists_rep a
    exact congrFun h v

theorem edge_turn (x : Read π s) {v w} (r : Turn π s v w) : edge x v = edge x w :=
  congrArg x (Quot.sound r)

def changeAt (π : Equiv.Perm (Visit n)) (f : Visit n → Bool) (v : Visit n) :=
  f v ^^ f (π.symm v)

def data (x : Read π s) (i : Fin n) := changeAt π (edge x) (i,false)

theorem change_eq (x : Read π s) (i : Fin n) (b) : changeAt π (edge x) (i,b) = data x i := by
  cases b
  · rfl
  unfold data changeAt
  cases h : s i
  · rw [edge_turn x (.after i h),edge_turn x (.before i h)]
  rw [edge_turn x (.along i false h),edge_turn x (.along i true h)]
  exact Bool.xor_comm _ _

theorem transversal (x : Read π s) (y : Read π t) (h : edge x = edge y)
    (i) (v : s i ≠ t i) : data x i = false := by
  unfold data changeAt
  cases a : s i <;> cases b : t i
  · exact (v (a.trans b.symm)).elim
  · rw [edge_turn x (.after i a),h,edge_turn y (.along i false b)]
    exact Bool.xor_self _
  · rw [edge_turn x (.along i false a),h,edge_turn y (.after i b)]
    exact Bool.xor_self _
  exact (v (a.trans b.symm)).elim

def Cyclic (π : Equiv.Perm (Visit n)) :=
  ∀ S : Set (Visit n), S.Nonempty → (∀ v ∈ S, π v ∈ S) → S = Set.univ

theorem from_changes (p : Cyclic π) {f g : Visit n → Bool} (o : Visit n)
    (a : f o = g o) (d : ∀ v, changeAt π f v = changeAt π g v) : f = g := by
  have t : {v | f v = g v} = Set.univ := by
    apply p _ ⟨o,a⟩
    intro v (b : f v = g v)
    have h := d (π v)
    rw [changeAt,changeAt,π.symm_apply_apply,b] at h
    exact Bool.xor_left_inj.mp h
  exact funext fun v => show v ∈ {w | f w = g w} by rw [t];trivial

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
