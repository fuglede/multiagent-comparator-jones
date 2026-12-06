import Proofs.FourStrandSquaredSevenFiveLongFifthCore
import Proofs.FourStrandSquaredSevenFiveLongEndPrefix

/-! Normalize the short initial run and recover the original signed exponents. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- Recover the signed runs after eliminating the area and alternating difference. -/
def fiveLongFifthRuns [Add K] [Sub K] [Mul K] (k : Int → K) (first : Bool) (s z : Int)
    (p d t e : K) : List (Bool × K) :=
  let (a,b) := fiveLongFifthInitial k first p d t e
  let x := p+e
  [(false,k s*a),(true,k s*b),(false,k s*(p-a)),(true,k s*d),(false,k s*e),
    (true,k s*(t-d)),(false,k (if s=1 then z else 1-z)+k s*(b+t-x))]

/-- For either remaining position, the reduced core and reconstructed word
agree with the original integer exponents. -/
theorem fiveLongFifth_normalized (first : Bool) (s a b c d e f g z : Int)
    (sign : s=1 ∨ s= -1) (selected : (if first then a else b)=s)
    (difference : z=0 ∨ z=1)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (balance : a+c+e+g-(b+d+f)=z)
    (core : forwardSevenSecondCore id a b c d (a+c+e) f z=0) :
    let P := s*(a+c)
    let D := s*d
    let T := s*(d+f)
    let E := s*e
    let Z := if s=1 then z else 1-z
    (Z=0 ∨ Z=1) ∧
      fiveLongFifthInitial id first P D T E = (s*a,s*b) ∧
      fiveLongFifthCore id first P D T E Z=0 ∧
      fiveLongFifthRuns id first s Z P D T E =
        [(false,a),(true,b),(false,c),(true,d),(false,e),(true,f),(false,g)] := by
  let A := s*a
  let B := s*b
  let C := s*c
  let D := s*d
  let F := s*f
  let P := s*(a+c)
  let T := s*(d+f)
  let E := s*e
  let Z := if s=1 then z else 1-z
  have square : s*s=1 := by rcases sign with rfl | rfl <;> decide
  have scale (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have scalePair (p q : Int) : (s*p)*(s*q)=p*q := by
    calc
      _ = (s*s)*(p*q) := by ac_rfl
      _ = p*q := by rw [square,Int.one_mul]
  have prefixSum : P+E=s*(a+c+e) := (Int.mul_add s (a+c) e).symm
  have third : P-A=C := by simp only [P,A,C,Int.mul_add]; omega
  have sixth : T-D=F := by simp only [T,D,F,Int.mul_add]; omega
  have areaNorm : A*B+P*D+(P+E)*F=0 := by
    rw [prefixSum]
    simpa only [A,B,P,D,F,scalePair] using area
  have product : A*B=E*D-(P+E)*T := by
    have times : T=D+F := Int.mul_add _ _ _
    rw [times,Int.mul_add,Int.add_mul P E D]
    omega
  have init : fiveLongFifthInitial id first P D T E = (A,B) := by
    cases first
    · have eq : B=1 := by dsimp [B]; change b=s at selected; rw [selected,square]
      have val : E*D-(P+E)*T=A := by rw [eq,Int.mul_one] at product; exact product.symm
      simp [fiveLongFifthInitial,eq,val]
    · have eq : A=1 := by dsimp [A]; change a=s at selected; rw [selected,square]
      have val : E*D-(P+E)*T=B := by rw [eq,Int.one_mul] at product; exact product.symm
      simp [fiveLongFifthInitial,eq,val]
  have normCore : forwardSevenSecondCore id A B C D (P+E) F Z=0 := by
    rw [prefixSum]
    rcases sign with rfl | rfl
    · simpa only [A,B,C,D,F,Z,Int.one_mul,ite_true] using core
    · have flipped := (forwardSevenSecondCore_negate a b c d (a+c+e) f z).trans core
      simpa [A,B,C,D,F,Z] using flipped
  have zCases : Z=0 ∨ Z=1 := by
    rcases sign with rfl | rfl <;> simp [Z] <;> omega
  have zRecover : (if s=1 then Z else 1-Z)=z := by
    rcases sign with rfl | rfl <;> simp [Z] <;> omega
  have terminal : (if s=1 then Z else 1-Z)+s*(B+T-(P+E))=g := by
    rw [zRecover,prefixSum]
    simp only [Int.mul_sub,Int.mul_add s B T,B,T,scale]
    omega
  change (Z=0 ∨ Z=1) ∧ fiveLongFifthInitial id first P D T E = (A,B) ∧
    fiveLongFifthCore id first P D T E Z=0 ∧ fiveLongFifthRuns id first s Z P D T E = _
  refine ⟨zCases,init,?_,?_⟩
  · unfold fiveLongFifthCore
    rw [init]
    change forwardSevenSecondCore id A B (P-A) D (P+E) (T-D) Z = 0
    rwa [third,sixth]
  · unfold fiveLongFifthRuns
    rw [init]
    change [(false,s*A),(true,s*B),(false,s*(P-A)),(true,s*D),(false,s*E),
      (true,s*(T-D)),(false,(if s=1 then Z else 1-Z)+s*(B+T-(P+E)))] = _
    rw [third,sixth,terminal]
    simp only [A,B,C,D,E,F,scale]

end Jones.TL₄.FoldKernelTransfer
