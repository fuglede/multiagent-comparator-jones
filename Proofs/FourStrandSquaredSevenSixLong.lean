import Proofs.FourStrandSquaredSevenThreeLongArea

/-! A capped-band certificate for seven squared runs with six longer runs. -/

namespace Jones.TL₄.FoldKernelTransfer

private abbrev Shape := Fin 7 → Int

private def signedRun (second : Bool) (n : Int) : KernelRun :=
  ⟨second,if n < 0 then .negative else .positive,n.natAbs⟩

private theorem signedRun_recovers (r : KernelRun) (positive : 0 < r.copies) :
    signedRun r.second r.signedCopies = r := by
  obtain ⟨side,sign,n⟩ := r
  change 0 < n at positive
  have nonneg : 0 ≤ (n:Int) := by omega
  cases sign <;> simp [signedRun,KernelRun.signedCopies,Sign.exponent,positive,Int.not_lt_of_ge nonneg]

private def shapeRejected (w : Shape) : Bool :=
  squaredForwardPackedBandReject (signedRun false (w 0))
    [signedRun true (w 1),signedRun false (w 2),signedRun true (w 3),
     signedRun false (w 4),signedRun true (w 5),signedRun false (w 6)]

private def cappedChoices (short : Fin 7) (sign : Sign) (h : Fin 7) : List Int :=
  if h = short then [sign.exponent] else [-3,3]

/-- With one short position and fixed sign there, check the six other
signed lengths after capping at three squares. -/
def sevenSixLongBandBatch (short : Fin 7) (sign : Sign) : Bool :=
  (sevenSquaredExponentTemplates (cappedChoices short sign)).all shapeRejected

private theorem only_one_short (r : Fin 7 → KernelRun) (h : Fin 7)
    (many : 6 ≤ ((List.finRange 7).filter fun i => 2 < (r i).copies).length)
    (short : (r h).copies = 1) (k : Fin 7) (distinct : k ≠ h) : 2 < (r k).copies := by
  let p := fun i : Fin 7 => decide (2 < (r i).copies)
  let small := (List.finRange 7).filter fun i => !p i
  have counts := List.length_eq_countP_add_countP p (l := List.finRange 7)
  simp only [List.length_finRange,List.countP_eq_length_filter] at counts
  change 7 = ((List.finRange 7).filter p).length+small.length at counts
  change 6 ≤ ((List.finRange 7).filter p).length at many
  have atMostOne : small.length ≤ 1 := by omega
  apply Classical.byContradiction
  intro notLong
  have hm : h ∈ small := List.mem_filter.mpr ⟨List.mem_finRange h,by simp [p,short]⟩
  have km : k ∈ small := List.mem_filter.mpr ⟨List.mem_finRange k,by simp [p,notLong]⟩
  have unique (xs : List (Fin 7)) (bound : xs.length ≤ 1) (hx : h ∈ xs) (kx : k ∈ xs) : k = h := by
    cases xs with
    | nil => simp at hx
    | cons head tail =>
      change tail.length + 1 ≤ 1 at bound
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty] at hx kx
      exact kx.trans hx.symm
  exact distinct (unique small atMostOne hm km)

/-- Checks for a single one-square run suffice to exclude a unit-Jones
first-to-first seven-run factor with at least six longer runs. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_at_least_six_long_of_batches
    (checked : ∀ (h : Fin 7), h.val < 6 → ∀ sign, sevenSixLongBandBatch h sign = true)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (many : 6 ≤ ([a,b,c,d,e,f,g].filter fun s => 2 < s.copies).length)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let r := fun i : Fin 7 => (#v[a,b,c,d,e,f,g])[i.val]
  let cap := fun s : KernelRun => s.capCopies 3
  let w := fun i => (cap (r i)).signedCopies
  have mapRuns : (List.finRange 7).map r = [a,b,c,d,e,f,g] := rfl
  have manyIndexed : 6 ≤ ((List.finRange 7).filter fun i => 2 < (r i).copies).length := by
    rw [← List.length_map r]
    change 6 ≤ (List.map r ((List.finRange 7).filter ((fun s : KernelRun => decide (2 < s.copies)) ∘ r))).length
    rw [← List.filter_map, mapRuns]
    exact many
  obtain ⟨s,mem,one⟩ := squared_first_seven_unitJones_has_unit_in_prefix
    v a b c d e f g ha hb hc hd he hf hg positive factor unit
  have selected : ∃ h : Fin 7, h.val < 6 ∧ r h = s := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
    · exact ⟨4,by decide,rfl⟩
    · exact ⟨5,by decide,rfl⟩
  obtain ⟨h,hPrefix,hRun⟩ := selected
  have hOne : (r h).copies = 1 := by rw [hRun]; exact one
  have pointwise (i : Fin 7) : w i ∈ cappedChoices h s.sign i := by
    by_cases same : i = h
    · subst i
      simp [w,cap,hRun,one,KernelRun.capCopies,KernelRun.signedCopies,cappedChoices]
    · have large := only_one_short r h manyIndexed hOne i same
      cases sign : (r i).sign <;>
        simp [w,cap,cappedChoices,same,KernelRun.signedCopies,KernelRun.capCopies,sign,Sign.exponent,
          Nat.min_eq_right (show 3 ≤ (r i).copies by omega)]
  have reject := List.all_eq_true.mp (checked h hPrefix s.sign) w
    (mem_sevenSquaredExponentTemplates _ _ pointwise)
  have decode (i : Fin 7) (side : Bool) (eq : (r i).second = side) :
      signedRun side (w i) = cap (r i) := by
    have runMem : r i ∈ [a,b,c,d,e,f,g] := by
      rw [← mapRuns]
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have posCap : 0 < (cap (r i)).copies := by
      have := positive _ runMem
      change 0 < min (r i).copies 3
      omega
    rw [← eq]
    exact signedRun_recovers _ posCap
  have alt : Alternating a [b,c,d,e,f,g] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) (.next (by simp [hf,hg]) .last)))))
  have noReject := squaredForwardPackedBandReject_eq_false_of_unitJones
    v a [b,c,d,e,f,g] alt ha positive factor unit
  change shapeRejected w = true at reject
  unfold shapeRejected at reject
  rw [decode 0 false ha,decode 1 true hb,decode 2 false hc,decode 3 true hd,decode 4 false he,
    decode 5 true hf,decode 6 false hg] at reject
  exact Bool.noConfusion (reject.symm.trans noReject)

end Jones.TL₄.FoldKernelTransfer
