import Proofs.SmoothingBlockCheck
import Proofs.SmoothingBlockEmbedding
import Proofs.ResolutionColumnInterval

/-!
# Local Temperley–Lieb cap relations in arbitrary closure contexts

A doubled cap splits off one internal circle. A cap, its adjacent
cap, and the original cap reduce to the original cap. The local
diagram checks occur on two and three strands and lift to any
larger braid without changing the suffix.
-/

namespace Jones.TemperleyLiebCaps

open SmoothingBlockReduction

/-- A cap and cup at the given generator. -/
def cap (i : Fin n) : Fin n × Routing := (i,.capCup)

private def interval (start : Nat) (fits : start+k ≤ n) (rows : Rows k) :
    Embedding k n rows where
  column c := c+start
  gap i := ⟨i.val+start,by have := i.isLt; omega⟩
  valid c hc := by omega
  injective x _ y _ same := by omega
  adjacent row _ := ⟨rfl,by change row.1.val+1+start = row.1.val+start+1; omega⟩

private theorem liftedCount (start : Nat) (fits : start+k ≤ n) {rows : Rows k}
    {diagram : List Edge} {circles : Nat} (red : Reduction rows diagram circles) (tail : Rows n) :
    componentCount (rows.map (ResolutionColumnInterval.liftRow start fits) ++ tail) =
      diagramCount (embedDiagram k n (fun c => c+start) diagram) tail + circles :=
  ((interval start fits rows).reduction red).componentCount_eq tail

private def oneCap : Rows 1 := [cap 0]
private def twoCaps : Rows 1 := [cap 0,cap 0]
private def oneDiagram : List Edge := boundaryDiagram oneCap

private theorem oneCheck : check oneCap oneDiagram 0 = true := by decide +kernel
private theorem twoCheck : check twoCaps oneDiagram 1 = true := by decide +kernel

/-- Repeating a cap at the same gap inserts one additional internal circle. -/
theorem cap_square (i : Fin n) (tail : Rows n) :
    componentCount (cap i :: cap i :: tail) = componentCount (cap i :: tail) + 1 := by
  have fit : i.val+1 ≤ n := i.isLt
  have image : ResolutionColumnInterval.liftRow i.val fit (cap (0 : Fin 1)) = cap i := by
    change cap (⟨0+i.val,_⟩ : Fin n) = cap i
    exact congrArg cap (Fin.ext (Nat.zero_add _))
  have one := liftedCount i.val fit (reductionOfCheck oneCap oneDiagram 0 oneCheck) tail
  have two := liftedCount i.val fit (reductionOfCheck twoCaps oneDiagram 1 twoCheck) tail
  simp only [oneCap,twoCaps,List.map_cons,List.map_nil,List.cons_append,List.nil_append,image,Nat.add_zero] at one two
  omega

private def rightCap : Rows 2 := [cap 1]
private def threeCaps : Rows 2 := [cap 1,cap 0,cap 1]
private def rightDiagram : List Edge := boundaryDiagram rightCap

private theorem rightCheck : check rightCap rightDiagram 0 = true := by decide +kernel
private theorem threeCheck : check threeCaps rightDiagram 0 = true := by decide +kernel

/-- Sandwiched adjacent caps reduce to a single cap at the higher gap. -/
theorem cap_sandwich_right (i j : Fin n) (adjacent : j.val+1 = i.val) (tail : Rows n) :
    componentCount (cap i :: cap j :: cap i :: tail) = componentCount (cap i :: tail) := by
  have fit : j.val+2 ≤ n := by have := i.isLt; omega
  have low : ResolutionColumnInterval.liftRow j.val fit (cap (0 : Fin 2)) = cap j := by
    change cap (⟨0+j.val,_⟩ : Fin n) = cap j
    exact congrArg cap (Fin.ext (Nat.zero_add _))
  have high : ResolutionColumnInterval.liftRow j.val fit (cap (1 : Fin 2)) = cap i := by
    change cap (⟨1+j.val,_⟩ : Fin n) = cap i
    exact congrArg cap (Fin.ext (by change 1+j.val = i.val; omega))
  have one := liftedCount j.val fit (reductionOfCheck rightCap rightDiagram 0 rightCheck) tail
  have three := liftedCount j.val fit (reductionOfCheck threeCaps rightDiagram 0 threeCheck) tail
  simp only [rightCap,threeCaps,List.map_cons,List.map_nil,List.cons_append,List.nil_append,low,high] at one three
  exact three.trans one.symm

end Jones.TemperleyLiebCaps
