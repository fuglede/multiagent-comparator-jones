import ArborescentTopology.StripThrough

/-!
# The two cancellations at a horizontal endpoint and the end curls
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

theorem pass_cancel (s high i j : Bool) (a b c d : ι) :
    Same (patch (n:=2) [pass s high i j (inl a) (inl b) (inr 0) (inr 1),
      pass (!s) high i j (inr 0) (inr 1) (inl c) (inl d)])
      (plain [.wire a c, .wire b d]) := by
  cases high
  · refine Same.trans ?_ ((Same.two (!s) j i b a d c).trans (Same.perm (.swap ..)))
    apply relabel (Equiv.swap 0 1)
    simp only [List.map_cons,List.map_nil,map_pass,Sum.map_inl,Sum.map_inr,id_eq,
      Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact .refl _
  exact Same.two s i j a b c d

theorem pass_lower (s high i : Bool) (a b : ι) :
    Same (patch (n:=1) [pass s high i (!i) (inl a) (inl b) (inr 0) (inr 0)]) (wire a b) := by
  cases i <;> cases high <;> cases s
  · exact Same.one false false a b
  · exact Same.one true false a b
  · exact Same.one true true a b
  · exact Same.one false true a b
  · exact (Same.one false true b a).trans (wire_flip b a)
  · exact (Same.one true true b a).trans (wire_flip b a)
  · exact (Same.one true false b a).trans (wire_flip b a)
  exact (Same.one false false b a).trans (wire_flip b a)

theorem pass_upper (s high i : Bool) (a b : ι) :
    Same (patch (n:=1) [pass s high i (!i) (inr 0) (inr 0) (inl a) (inl b)]) (wire a b) := by
  have t := pass_lower s high (!i) a b
  rw [← pass_first,← pass_last,Bool.not_not]
  exact t

theorem pass_ends (s high i j : Bool) (a b c d : ι) :
    Same (patch (n:=2) [pass s high i j (inl a) (inl b) (inr 0) (inr 1),
      pass s high (!i) j (inl c) (inr 1) (inr 0) (inl d)])
      (plain [.wire a c, .wire b d]) := by
  have p := pass_cancel s high i j a b c d
  rw [← pass_first (!s) high i j (inr (0 : Fin 2)) (inr 1) (inl c) (inl d), Bool.not_not] at p
  exact p

theorem pass_starts (s high i j : Bool) (a b c d : ι) :
    Same (patch (n:=2) [pass s high (!i) j (inr 0) (inl b) (inl a) (inr 1),
      pass s high i j (inr 0) (inr 1) (inl c) (inl d)])
      (plain [.wire a c, .wire b d]) := by
  have p := pass_cancel (!s) high i j a b c d
  rw [← pass_first (!s) high i j (inl a) (inl b) (inr (0 : Fin 2)) (inr 1), Bool.not_not] at p
  exact p

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
