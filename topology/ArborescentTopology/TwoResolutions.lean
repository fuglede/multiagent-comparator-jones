import ArborescentTopology.StateLoops

/-!
# Counting circuits in two states by the changes of their binary labels
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch CircuitOrder

namespace Bracket

variable {n : ℕ} {π : Equiv.Perm (Visit n)} {s t : Fin n → Bool}

abbrev Match (s t : Fin n → Bool) := {i : Fin n // s i = t i}

def width (s t : Fin n → Bool) := ({i | s i ≠ t i} : Finset _).card

theorem partition (s t : Fin n → Bool) : Nat.card (Match s t) + width s t = n := by
  unfold Match
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,width,
    Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]

/-- At each crossing we need only the parity of the two changes, except
where the smoothings coincide. There we also keep the first change. -/
def encode (o : Visit n) (z : Read π s × Read π t) :
    (Bool × Bool) × (Fin n → Bool) × (Match s t → Bool) :=
  ((edge z.1 o,edge z.2 o),(fun i => data z.1 i ^^ data z.2 i),fun i => data z.1 i.val)

theorem exchange (a b c d : Bool) : (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by
  revert a b c d
  decide

theorem injective (p : Cyclic π) (o : Visit n) :
    Function.Injective (encode (π := π) (s := s) (t := t) o) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ e
  have a : edge x o = edge x' o := congrArg (fun z => z.1.1) e
  have b : edge y o = edge y' o := congrArg (fun z => z.1.2) e
  have c (i) : (data x i ^^ data y i) = (data x' i ^^ data y' i) :=
    congrArg (fun z => z.2.1 i) e
  let u : Read π s := fun i => x i ^^ x' i
  let v : Read π t := fun i => y i ^^ y' i
  have xor (j k l m : Bool) :
      ((j ^^ k) ^^ (l ^^ m)) = ((j ^^ l) ^^ (k ^^ m)) := by revert j k l m;decide
  have same : edge u = edge v := by
    refine from_changes p o ?_ ?_
    · change (edge x o ^^ edge x' o) = (edge y o ^^ edge y' o)
      rw [a,b,Bool.xor_self,Bool.xor_self]
    rintro ⟨i,r⟩
    rw [change_eq,change_eq]
    have h := exchange _ _ _ _ (c i)
    unfold data changeAt at *
    rw [xor,xor (edge y (i,false))] at h
    exact h
  have first : edge x = edge x' := by
    refine from_changes p o a ?_
    rintro ⟨i,r⟩
    rw [change_eq,change_eq]
    by_cases h : s i = t i
    · exact congrArg (fun z => z.2.2 ⟨i,h⟩) e
    have d := transversal u v same i h
    suffices (data x i ^^ data x' i) = false from
      Bool.xor_left_inj.mp (this.trans (Bool.xor_self _).symm)
    unfold data changeAt
    rw [xor]
    exact d
  have ex := edge_inj first
  subst x'
  refine Prod.ext rfl (edge_inj (from_changes p o b ?_))
  rintro ⟨i,r⟩
  rw [change_eq,change_eq]
  exact Bool.xor_right_inj.mp (c i)

theorem joint_bound (p : Cyclic π) (k : 0 < n) (s t : Fin n → Bool) :
    loops π s + loops π t + width s t ≤ 2*n+2 := by
  have b := Nat.card_le_card_of_injective _ (injective (s := s) (t := t) p (⟨0,k⟩,false))
  have g : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  simp only [Read,Nat.card_prod,Nat.card_fun,g,Nat.card_fin,← pow_add] at b
  rw [show 2*2 = (2:ℕ)^2 by decide,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at b
  unfold loops
  have := partition s t
  omega

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
