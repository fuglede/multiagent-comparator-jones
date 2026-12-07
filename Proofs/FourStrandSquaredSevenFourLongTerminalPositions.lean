import Proofs.FourStrandSquaredSevenFourLongSecondFourthTerminalProfile

/-! Paired packed-band exclusions for the other short-terminal positions. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Short positions in the prefix, up to prefix reflection, when the
seventh run is also short. -/
def sevenFourLongTerminalPairs : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3)]

theorem sevenFourLongTerminalPair_representative (i j : Fin 7) (ordered : i < j) (inPrefix : j.val < 6) :
    (i,j) ∈ sevenFourLongTerminalPairs ∨
      (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ∈ sevenFourLongTerminalPairs := by
  revert i j
  decide +kernel

/-- The terminal-short pairs ruled out by the packed bands alone. -/
def sevenFourLongTerminalBandPairs : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3)]

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem terminal01 : sevenSquaredRefinedProfileCheck [0,1,6] (fun _ => false)=true := by decide +kernel
private theorem terminal02 : sevenSquaredRefinedProfileCheck [0,2,6] (fun _ => false)=true := by decide +kernel
private theorem terminal03 : sevenSquaredRefinedProfileCheck [0,3,6] (fun _ => false)=true := by decide +kernel
private theorem terminal04 : sevenSquaredRefinedProfileCheck [0,4,6] (fun _ => false)=true := by decide +kernel
private theorem terminal12 : sevenSquaredRefinedProfileCheck [1,2,6] (fun _ => false)=true := by decide +kernel
private theorem terminal23 : sevenSquaredRefinedProfileCheck [2,3,6] (fun _ => false)=true := by decide +kernel

end

theorem sevenFourLongTerminalBandPairs_checked (i j : Fin 7) (mem : (i,j) ∈ sevenFourLongTerminalBandPairs) :
    sevenSquaredRefinedProfileCheck [i,j,6] (fun _ => false)=true := by
  simp only [sevenFourLongTerminalBandPairs,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with h | h | h | h | h | h <;> injection h with e1 e2 <;> subst i <;> subst j
  · exact terminal01
  · exact terminal02
  · exact terminal03
  · exact terminal04
  · exact terminal12
  · exact terminal23

end Jones.TL₄.FoldKernelTransfer
