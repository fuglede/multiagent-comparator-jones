import Proofs.SignedArtinMoves

/-! A cyclic braid without a short cancellation has constant signs on
each run of a single generator. -/

namespace Jones.BraidRunSigns

open SignedArtin

private def extend (i : Fin n) (w : BraidWord n) : List (BraidWord n) :=
  match w with
  | [] => [[⟨i,.positive⟩],[⟨i,.negative⟩]]
  | c :: _ =>
    if c.index = i then [⟨i,c.sign⟩ :: w]
    else [⟨i,.positive⟩ :: w,⟨i,.negative⟩ :: w]

/-- Signings that are constant on each run of one generator. -/
def signings : List (Fin n) → List (BraidWord n)
  | [] => [[]]
  | i :: rest => (signings rest).flatMap (extend i)

/-- Consecutive opposite signs on one generator give an Artin cancellation. -/
theorem signed_or_cancel (w : BraidWord n) :
    w ∈ signings (w.map Crossing.index) ∨
      ∃ small : BraidWord n, small.length+2 = w.length ∧ Equivalent w small := by
  induction w with
  | nil => exact .inl List.mem_cons_self
  | cons c w ih =>
    rcases ih with eligible | ⟨small,len,move⟩
    · obtain ⟨i,s⟩ := c
      cases w with
      | nil => cases s <;> exact .inl (by simp [signings,extend])
      | cons d w =>
        change (⟨i,s⟩ :: d :: w) ∈ (signings ((d :: w).map Crossing.index)).flatMap (extend i) ∨ _
        by_cases sameIndex : d.index = i
        · by_cases sameSign : d.sign = s
          · exact .inl (List.mem_flatMap.mpr ⟨d :: w,eligible,by simp [extend,sameIndex,sameSign]⟩)
          · have pair : d = ⟨i,s.flip⟩ := by
              cases d with
              | mk j t =>
                change j = i at sameIndex
                subst j
                cases s <;> cases t <;> simp_all [Sign.flip]
            exact .inr ⟨w,by simp,by
              rw [pair]
              exact .step (.context [] w (.cancel i s))⟩
        · exact .inl (List.mem_flatMap.mpr
            ⟨d :: w,eligible,by cases s <;> simp [extend,sameIndex]⟩)
    · exact .inr ⟨c :: small,by simp; omega,by simpa using move.context [c] []⟩

/-- The first and last signs must agree when their indices agree. -/
def seamSigns : BraidWord n → Bool
  | [] => true
  | c :: tail => (c :: tail).getLast?.all fun d => d.index != c.index || d.sign == c.sign

/-- Opposite crossings across the cyclic seam can be brought together and canceled. -/
theorem seam_or_cancel (w : BraidWord n) :
    seamSigns w = true ∨ ∃ small : BraidWord n, small.length+2 = w.length ∧
      MarkovEquivalent ⟨n,w⟩ ⟨n,small⟩ := by
  by_cases ok : seamSigns w = true
  · exact .inl ok
  cases w with
  | nil => simp [seamSigns] at ok
  | cons c tail =>
    cases tail with
    | nil => simp [seamSigns] at ok
    | cons d more =>
      cases h : (d :: more).getLast? with
      | none => simp at h
      | some last =>
        have bad : last.index = c.index ∧ last.sign ≠ c.sign := by
          simpa [seamSigns,List.getLast?_cons_cons,h,Bool.or_eq_true,beq_iff_eq,
            bne_iff_ne] using ok
        obtain ⟨body,equal⟩ := List.getLast?_eq_some_iff.mp h
        have opposite : c = ⟨last.index,last.sign.flip⟩ := by
          obtain ⟨i,s⟩ := c
          obtain ⟨j,t⟩ := last
          cases s <;> cases t <;> simp_all [Sign.flip]
        have move : MarkovEquivalent ⟨n,c :: (body ++ [last])⟩ ⟨n,last :: c :: body⟩ := by
          simpa only [List.cons_append,List.singleton_append,List.nil_append] using
            MarkovEquivalent.step (.cycle (c :: body) [last])
        have cancel : MarkovEquivalent ⟨n,last :: c :: body⟩ ⟨n,body⟩ := by
          rw [opposite]
          exact .step (.artin (.context [] body (.cancel last.index last.sign)))
        exact .inr ⟨body,by simp [equal],equal ▸ move.trans cancel⟩

end Jones.BraidRunSigns
