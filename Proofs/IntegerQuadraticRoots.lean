import Init.Data.Nat.Sqrt.Lemmas
import Init.Grind

/-! Exact candidate roots for nondegenerate integer quadratics. -/

namespace Jones

open Lean.Grind

/-- The signed square roots of an integer, or an empty list if there are none. -/
def integerSquareRoots (n : Int) : List Int :=
  let r : Int := n.toNat.sqrt
  if r*r=n then [r,-r] else []

private theorem sqrt_exact_product (n : Nat) : (n*n).sqrt = n := by
  apply Nat.le_antisymm
  · exact Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (n*n))
  · exact Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (n*n)))

theorem mem_integerSquareRoots_of_square (n x : Int) (square : x*x=n) :
    x ∈ integerSquareRoots n := by
  have natSquare : x.natAbs*x.natAbs = n.toNat := by
    have equality : ((x.natAbs*x.natAbs : Nat):Int) = n := Int.natAbs_mul_self.trans square
    simpa only [Int.toNat_natCast] using congrArg Int.toNat equality
  have absEq : x.natAbs = n.toNat.sqrt := by rw [← natSquare,sqrt_exact_product]
  let r : Int := n.toNat.sqrt
  have rSquare : r*r = n := by
    rw [← Int.natCast_mul]
    change ((n.toNat.sqrt*n.toNat.sqrt : Nat):Int) = n
    rw [← absEq,Int.natAbs_mul_self,square]
  change x ∈ if r*r=n then [r,-r] else []
  rw [ite_eq_left rSquare]
  exact (by simpa using Int.natAbs_eq_iff.mp absEq)

/-- Candidates for the roots of an integer quadratic. -/
def integerQuadraticRoots (a b c : Int) : List Int :=
  if a=0 then [] else
    ((integerSquareRoots (b*b-4*a*c)).filter fun x => (x-b)%(2*a)==0).map fun x => (x-b)/(2*a)

/-- Every integer root of a nondegenerate quadratic is enumerated. -/
theorem mem_integerQuadraticRoots_of_root (a b c n : Int) (lead : a ≠ 0)
    (root : a*n*n+b*n+c=0) : n ∈ integerQuadraticRoots a b c := by
  let x := 2*a*n+b
  have square : x*x = b*b-4*a*c := by
    calc
      _ = b*b-4*a*c+4*a*(a*n*n+b*n+c) := by dsimp [x]; grind only
      _ = _ := by rw [root]; simp
  have member := mem_integerSquareRoots_of_square _ x square
  have difference : x-b=n*(2*a) := by dsimp [x]; grind only
  have even : (x-b)%(2*a)=0 := by
    rw [difference]
    exact Int.emod_eq_zero_of_dvd ⟨n,Int.mul_comm _ _⟩
  have value : (x-b)/(2*a)=n := by
    rw [difference,Int.mul_ediv_cancel _ (by omega)]
  rw [integerQuadraticRoots,ite_eq_right lead]
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨member,by simp [even]⟩,value⟩

end Jones
