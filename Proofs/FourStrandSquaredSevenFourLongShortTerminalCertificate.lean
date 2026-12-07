import Proofs.FourStrandSquaredSevenFiveLongFifthNormalize
import Proofs.FourStrandSquaredSevenFiveLongSecondFifthRegions
import Proofs.FourStrandThirdTraceTransfer
import Proofs.IntegerPolynomialHorner

/-! Integer root certificates when the second, fifth, and seventh runs are short. -/

namespace Jones.TL₄.FoldKernelTransfer.FourLongShortTerminal

open HornerPolynomial

def prefixSum (s z e g t : Int) : Int := 1+t+SecondFifth.shift s z-g-e

def allowed (p t e z : Int) : Bool :=
  (-3 ≤ p && p ≤ 1) || t == 0 ||
    (if e=1 then t == -1 || t == 1 || t == -3 else t == 1 || (t == 2 && z == 1 && p ≤ -4))

def longSigns (p d t e : Int) : Bool :=
  let a := e*d-(p+e)*t
  let c := p-a
  let f := t-d
  3 ≤ a.natAbs && 3 ≤ c.natAbs && 3 ≤ d.natAbs && 3 ≤ f.natAbs &&
    a*c < 0 && d*f < 0 && (a*d).sign == e

def fourthVariable : HornerPolynomial := ⟨[0,1]⟩

def secondPolynomial (p t e z : Int) : HornerPolynomial :=
  fiveLongFifthCore const false (const p) fourthVariable (const t) (const e) (const z)

def thirdPolynomial (s p t e z : Int) : HornerPolynomial :=
  ThirdTraceJet.traceThird const (fiveLongFifthRuns const false s z (const p) fourthVariable (const t) (const e))

def centered (radius : Nat) : List Int :=
  (List.range (2*radius-1)).map fun n => Int.ofNat n+1-(radius:Int)

def excludeRoots (s z p e t : Int) (radius : Nat) : Bool :=
  (centered radius).all fun d =>
    !longSigns p d t e || fiveLongFifthCore id false p d t e z != 0 ||
      ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p d t e) != 0

def checkRow (s z p e t : Int) : Bool :=
  let second := secondPolynomial p t e z
  if !allowed p t e z then true
  else if second.leadingDominates 16 then excludeRoots s z p e t 16
  else if second.leadingDominates 64 then excludeRoots s z p e t 64
  else (thirdPolynomial s p t e z).leadingDominates 16 && excludeRoots s z p e t 16

private def sumValues : List Int := (List.range 13).map fun n => Int.ofNat n-8

private def check (s z : Int) : Bool :=
  ([1,-1] : List Int).all fun e => ([-2,-1,1,2] : List Int).all fun g =>
    sumValues.all fun t => checkRow s z (prefixSum s z e g t) e t

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem check_pos_zero : check 1 0 = true := by decide +kernel
private theorem check_pos_one : check 1 1 = true := by decide +kernel
private theorem check_neg_zero : check (-1) 0 = true := by decide +kernel
private theorem check_neg_one : check (-1) 1 = true := by decide +kernel

end

/-- Each row in the bounded normalized range has a checked derivative obstruction. -/
theorem row_checked (s z e g t : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (fifth : e=1 ∨ e= -1) (terminal : g ∈ ([-2,-1,1,2] : List Int))
    (sumBound : -8 ≤ t ∧ t ≤ 4) : checkRow s z (prefixSum s z e g t) e t=true := by
  have batch : check s z=true := by
    rcases sign with rfl | rfl <;> rcases diff with rfl | rfl
    · exact check_pos_zero
    · exact check_pos_one
    · exact check_neg_zero
    · exact check_neg_one
  have eMem : e ∈ ([1,-1] : List Int) := by rcases fifth with rfl | rfl <;> simp
  have sumMem : t ∈ sumValues := by
    apply List.mem_map.mpr
    let index := (t+8).toNat
    have value : Int.ofNat index=t+8 := by dsimp [index]; omega
    refine ⟨index,List.mem_range.mpr (by omega),?_⟩
    change Int.ofNat index-8=t
    omega
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp batch e eMem) g terminal) t sumMem

end Jones.TL₄.FoldKernelTransfer.FourLongShortTerminal
