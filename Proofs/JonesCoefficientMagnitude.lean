import Proofs.KhovanovAdequacy
import Proofs.SmoothingIdentityDiagram

/-! A coarse integer coefficient bound suffices for exact radix tests. -/

namespace Jones.CoefficientMagnitude

open SmoothingOrientation

private theorem circles_le (ss : List (SmoothRow n)) :
    componentCount (ss.map toRouting) ≤ n+1+ss.length := by
  induction ss with
  | nil => simp [Khovanov.Adequacy.componentCount_nil]
  | cons row rest ih =>
    obtain ⟨i,cup⟩ := row
    have vertical := SmoothingBlockReduction.componentCount_vertical_cons i (rest.map toRouting)
    cases cup
    · change componentCount ((i,.vertical)::rest.map toRouting) ≤ n+1+(rest.length+1)
      rw [vertical]
      omega
    · have h := componentCount_switch ((i,false)::rest) (r := 0) (i := i) rfl
      change componentCount ((i,.vertical)::rest.map toRouting) + 1 =
        componentCount ((i,.capCup)::rest.map toRouting) ∨
        componentCount ((i,.capCup)::rest.map toRouting) + 1 =
          componentCount ((i,.vertical)::rest.map toRouting) at h
      rw [vertical] at h
      change componentCount ((i,.capCup)::rest.map toRouting) ≤ n+1+(rest.length+1)
      omega

private theorem state_rows (w : BraidWord n) {rs : List (Fin n × Routing)} {e : Int}
    (state : (rs,e) ∈ bracketStates w) :
    ∃ ss : List (SmoothRow n), ss.map toRouting = rs ∧ ss.length = w.length := by
  induction w generalizing rs e with
  | nil =>
    simp only [bracketStates,List.mem_singleton,Prod.mk.injEq] at state
    exact ⟨[],state.1.symm,rfl⟩
  | cons c w ih =>
    simp only [bracketStates,List.mem_flatMap] at state
    obtain ⟨⟨rows,exp⟩,member,choice⟩ := state
    obtain ⟨ss,eq,length⟩ := ih member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    rcases choice with h | h
    · exact ⟨(c.index,false)::ss,by simpa [List.map_cons,toRouting,eq] using (congrArg Prod.fst h).symm,
        by simp [length]⟩
    · exact ⟨(c.index,true)::ss,by simpa [List.map_cons,toRouting,eq] using (congrArg Prod.fst h).symm,
        by simp [length]⟩

private theorem number_of_states (w : BraidWord n) : (bracketStates w).length = 2^w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [bracketStates,List.length_flatMap,List.length_cons,Nat.pow_succ]
    have lengths : ((bracketStates w).map fun (rs,e) =>
        [((c.index,.vertical)::rs,e+c.sign.exponent),((c.index,.capCup)::rs,e-c.sign.exponent)].length) =
        List.replicate (bracketStates w).length 2 := by
      rw [← List.map_const']
      apply List.map_congr_left
      rintro ⟨rs,e⟩ _
      rfl
    rw [lengths,List.sum_replicate_nat,ih]

private theorem loop_magnitude (m : Nat) (e : Int) : (loopPowerCoefficient m e).natAbs ≤ 2^m := by
  induction m generalizing e with
  | zero => unfold loopPowerCoefficient oneCoefficient; split <;> decide
  | succ m ih =>
    unfold loopPowerCoefficient
    have step := Int.natAbs_sub_le (-loopPowerCoefficient m (e-2)) (loopPowerCoefficient m (e+2))
    have a := ih (e-2)
    have b := ih (e+2)
    rw [Int.natAbs_neg] at step
    rw [Nat.pow_succ]
    omega

private theorem sum_bound {α : Type} (l : List α) (f : α → Int) (limit : Nat)
    (small : ∀ a ∈ l, (f a).natAbs ≤ limit) : ((l.map f).sum).natAbs ≤ l.length * limit := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := small a List.mem_cons_self
    have tail := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have bound := Int.natAbs_add_le (f a) (l.map f).sum
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- A word of length L on n + 1 strands has coefficient magnitudes
bounded by 2^(n + 2L). The bound counts all smoothing states and uses
at most n + L loop factors in each. -/
theorem jones_coefficient_bound (b : Braid) (e : Int) :
    (jonesCoefficient b e).natAbs ≤ 2^(b.gaps+2*b.word.length) := by
  obtain ⟨n,w⟩ := b
  let shift := Khovanov.writhe w
  let f : List (Fin n × Routing) × Int → Int := fun (rs,exp) => loopPowerCoefficient (componentCount rs-1) (e+3*shift-exp)
  change (Khovanov.paritySign shift * ((bracketStates w).map f).sum).natAbs ≤ 2^(n+2*w.length)
  have gentle : (Khovanov.paritySign shift).natAbs = 1 := by
    unfold Khovanov.paritySign
    split <;> decide
  rw [Int.natAbs_mul,gentle,Nat.one_mul]
  have h := sum_bound (bracketStates w) f (2^(n+w.length)) (by
    rintro ⟨rs,exp⟩ member
    obtain ⟨ss,eq,length⟩ := state_rows w member
    have circles := circles_le ss
    rw [eq,length] at circles
    exact Nat.le_trans (loop_magnitude _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  rw [number_of_states,← Nat.pow_add] at h
  have expEq : w.length+(n+w.length) = n+2*w.length := by omega
  rwa [expEq] at h

end Jones.CoefficientMagnitude
