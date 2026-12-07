import Proofs.FourStrandSquaredSevenFourLongSecondFourthTerminalArithmetic
import Proofs.FourStrandSquaredSevenFourLongSecondFourthTerminalProfile
import Proofs.FourStrandSquaredSevenFiveLongEndPrefix

/-! Exclude the second, fourth, and terminal short positions and their reflection. -/

namespace Jones.TL₄.FoldKernelTransfer

open FourLongSecondFourthTerminal

/-- Two single squares at the second and fourth positions and a short
last run cannot survive the area and second trace derivative. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fourLong_second_fourth_terminal
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([1,3,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := b.signedCopies
  let A := s*a.signedCopies
  let C := s*c.signedCopies
  let E := s*e.signedCopies
  let F := s*f.signedCopies
  let G := s*g.signedCopies
  let H := if s=1 then G else G+1
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let X := s*x
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  have ⟨equal,bOne⟩ := squared_first_seven_unitJones_fourLong_second_fourth_terminal_profile
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have sign : s=1 ∨ s= -1 := b.signedCopies_of_single_square bOne
  have square : s*s=1 := by rcases sign with hs | hs <;> simp [hs]
  have absS : s.natAbs=1 := by rcases sign with hs | hs <;> rw [hs] <;> decide
  have absScaled (r : KernelRun) : (s*r.signedCopies).natAbs=r.copies := by
    rw [Int.natAbs_mul,absS,Nat.one_mul,r.signedCopies_natAbs]
  have scalePair (n m : Int) : (s*n)*(s*m)=n*m := by
    rw [show (s*n)*(s*m)=(s*s)*(n*m) by ac_rfl,square,Int.one_mul]
  have bValue : s*b.signedCopies=1 := square
  have dValue : s*d.signedCopies=1 := by rw [← equal]; exact bValue
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  change z=0 ∨ z=1 at diff
  have second := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  change forwardSevenSecondCore id a.signedCopies b.signedCopies c.signedCopies d.signedCopies x f.signedCopies z=0 at second
  have zCases : Z=0 ∨ Z=1 := by
    unfold Z
    split <;> omega
  have scaledDiff : s*z=X+G-(1+1+F) := by
    change s*(x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies))=_
    rw [Int.mul_sub,Int.mul_add,Int.mul_add s (b.signedCopies+d.signedCopies) f.signedCopies,
      Int.mul_add s b.signedCopies d.signedCopies,bValue,dValue]
  have zScaled : s*z = if s=1 then Z else Z-1 := by
    rcases sign with hs | hs <;> simp [Z,hs] <;> omega
  have xValue : X=F+(2+Z-H) := by
    rw [zScaled] at scaledDiff
    by_cases hs : s=1 <;> simp only [H,hs,ite_true,ite_false] at scaledDiff ⊢ <;> omega
  have total : X=A+C+E := by
    change s*(a.signedCopies+c.signedCopies+e.signedCopies)=_
    simp only [Int.mul_add]
    rfl
  have normArea : A+(A+C)+X*F=0 := by
    have norm : (s*a.signedCopies)*(s*b.signedCopies) +
        (s*(a.signedCopies+c.signedCopies))*(s*d.signedCopies) + (s*x)*(s*f.signedCopies)=0 := by
      simpa only [scalePair] using area
    rw [bValue,dValue,Int.mul_one,Int.mul_one,Int.mul_add] at norm
    exact norm
  have cValue : C= -2*A-F*X := by rw [Int.mul_comm X F] at normArea; omega
  have normSecond : forwardSevenSecondCore id A 1 C 1 X F Z=0 := by
    suffices forwardSevenSecondCore id A (s*b.signedCopies) C (s*d.signedCopies) X F Z=0 by
      simpa only [bValue,dValue] using this
    rcases sign with hs | hs
    · simpa only [A,C,X,F,Z,hs,ite_true,Int.one_mul] using second
    · have flipped := (forwardSevenSecondCore_negate a.signedCopies b.signedCopies c.signedCopies
        d.signedCopies x f.signedCopies z).trans second
      simpa only [A,C,X,F,Z,hs,show (-1:Int) ≠ 1 by decide,ite_false,Int.neg_one_mul] using flipped
  have root : FourLongSecondFourthTerminal.core id A F Z H=0 := by
    simp only [FourLongSecondFourthTerminal.core,id_eq,← xValue,← cValue]
    exact normSecond
  have gAbs : G.natAbs=g.copies := absScaled g
  have gShort : g.copies ≤ 2 := bounds 6
  have hBound : -2 ≤ H ∧ H ≤ 3 := by unfold H; split <;> omega
  have aLong : 3 ≤ A.natAbs := by rw [absScaled]; exact bounds 0
  have cLong : 3 ≤ C.natAbs := by rw [absScaled]; exact bounds 2
  have eLong : 3 ≤ E.natAbs := by rw [absScaled]; exact bounds 4
  have fAbs : 3 ≤ F.natAbs := by rw [absScaled]; exact bounds 5
  have fLong : F ≤ -3 ∨ 3 ≤ F := by omega
  have valid : long A F Z H=true := by
    have cRecover : -2*A-F*(F+2+Z-H)=C := by
      have form : F+2+Z-H=X := by omega
      rw [form,← cValue]
    have eRecover : F+2+Z-H-A-C=E := by omega
    simp [long,cRecover,eRecover,aLong,cLong,eLong]
  exact core_ne A F Z H zCases hBound fLong valid root

end Jones.TL₄.FoldKernelTransfer
