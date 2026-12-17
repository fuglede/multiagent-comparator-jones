import ArborescentTopology.StripAttach

/-!
# The horizontal interval joining the two columns
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

open Model.Part

namespace Strip

theorem pair_elbows (t u : Bool) (l r a b c d : ι) :
    Same (patch (pair (.elbow true t) (.elbow false u) l r a b c d))
      (wire (endAt t a c) (endAt u b d)) := by
  simp only [pair,Tile.draw,List.cons_append,List.nil_append]
  refine (patch_flip _ _ _).trans ?_
  have h (t : Bool) (a c : ι) : endAt t (inl a) (inl c) = (inl (endAt t a c) : ι ⊕ Fin 1) :=
    by cases t <;> rfl
  rw [h,h]
  refine (single_wire (endAt t a c) _).trans ?_
  exact .refl _

theorem join_opposite (ι : Type) (t u : Bool) :
    Slide ι (.elbow true t) (.elbow false u) (.elbow true u) (.elbow false t)
      .straight .straight := by
  intro l r a b c d
  refine ((cap_straight _ _ ..).trans (pair_elbows _ _ ..)).trans ?_
  exact (wire_flip _ _).trans ((base_straight _ _ ..).trans (pair_elbows _ _ ..)).symm

theorem join_upper (ι : Type) (s z i : Bool) :
    Slide ι (.elbow true true) (.elbow false true) (.elbow true true) (.elbow false true)
      .straight (.exchange s z i (!i)) := by
  intro l r a b c d
  refine Same.trans ?_ ((base_straight _ _ ..).trans (pair_elbows _ _ ..)).symm
  simp only [cap,Tile.draw,Bridge.draw,List.cons_append,List.nil_append]
  refine (erase_wire (n:=2) 1 (inr 0) rfl _).trans ?_
  simp only [List.map_cons,List.map_nil,map_pass]
  refine (erase_wire (n:=1) 1 (inr 0) rfl _).trans ?_
  simp only [List.map_cons,List.map_nil,map_pass]
  exact (pass_upper s z i c d).trans (wire_flip c d)

theorem join_lower (ι : Type) (s z i : Bool) :
    Slide ι (.elbow true false) (.elbow false false) (.elbow true false) (.elbow false false)
      (.exchange s z i (!i)) .straight := by
  intro l r a b c d
  refine ((cap_straight _ _ ..).trans (pair_elbows _ _ ..)).trans (Same.symm ?_)
  simp only [base,Tile.draw,Bridge.draw,List.cons_append,List.nil_append]
  refine (patch_perm (.swap ..)).trans ((erase_opposite (n:=2) 2 (inr 1) rfl _).trans ?_)
  simp only [List.map_cons,List.map_nil,map_pass]
  refine (patch_perm (.swap ..)).trans ((erase_opposite (n:=1) 1 (inr 0) rfl _).trans ?_)
  simp only [List.map_cons,List.map_nil,map_pass]
  exact pass_lower s z i a b

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
