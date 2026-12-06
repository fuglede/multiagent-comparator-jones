import Proofs.FourStrandSquaredSevenOneUnit

/-! A two-band certificate for the positions of two single-square runs. -/

namespace Jones.TL₄.FoldKernelTransfer

private def twoUnitChoices (i j k : Fin 7) : List Int :=
  if k = i ∨ k = j then [-1,1] else [-2,2]

private def extendLongExponent (x : Int) : Int :=
  if x = -2 then -3 else if x = 2 then 3 else x

private def pairCapTwo (i j : Fin 7) : List (List Int) :=
  (sevenSquaredExponentTemplates (twoUnitChoices i j)).map List.ofFn

/-- With five longer runs, the signs at cap two also determine the cap-three profile. -/
def sevenFiveLongPairCheck (i j : Fin 7) : Bool :=
  (pairCapTwo i j).all fun w =>
    sevenSquaredPackedBandReject 2 w ||
      sevenSquaredPackedBandReject 4 (w.map extendLongExponent)

/-- The cap-three profiles for a pair that pass both packed bands. -/
def sevenFiveLongPairSurvivors (i j : Fin 7) : List (List Int) :=
  (((pairCapTwo i j).filter fun w => !sevenSquaredPackedBandReject 2 w).map
    (List.map extendLongExponent)).filter fun w => !sevenSquaredPackedBandReject 4 w

private theorem clipped_choices (r : KernelRun) (i j k : Fin 7)
    (bounds : if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies) :
    capSquaredExponent 2 r.signedCopies ∈ twoUnitChoices i j k ∧
      extendLongExponent (capSquaredExponent 2 r.signedCopies) = capSquaredExponent 3 r.signedCopies := by
  rw [← KernelRun.capCopies_signedCopies,← KernelRun.capCopies_signedCopies]
  have sign (cap : Nat) : (r.capCopies cap).sign = r.sign := rfl
  by_cases short : k = i ∨ k = j
  · have one : r.copies = 1 := by simpa only [ite_eq_left short] using bounds
    have capTwo : (r.capCopies 2).copies = 1 := by simp [KernelRun.capCopies,one]
    have capThree : (r.capCopies 3).copies = 1 := by simp [KernelRun.capCopies,one]
    simp only [twoUnitChoices,ite_eq_left short,KernelRun.signedCopies,sign,capTwo,capThree]
    cases r.sign <;> decide
  · have long : 3 ≤ r.copies := by simpa only [ite_eq_right short] using bounds
    have capTwo : (r.capCopies 2).copies = 2 := Nat.min_eq_right (by omega)
    have capThree : (r.capCopies 3).copies = 3 := Nat.min_eq_right long
    simp only [twoUnitChoices,ite_eq_right short,KernelRun.signedCopies,sign,capTwo,capThree]
    cases r.sign <;> decide

/-- The signed caps of an actual unit-Jones seed survive both packed bands. -/
theorem sevenFiveLongPairSurvivors_mem_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (i j : Fin 7)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ([a,b,c,d,e,f,g].map KernelRun.signedCopies).map (capSquaredExponent 3) ∈
      sevenFiveLongPairSurvivors i j := by
  let r := fun k : Fin 7 => (#v[a,b,c,d,e,f,g])[k.val]
  let w := [a,b,c,d,e,f,g].map KernelRun.signedCopies
  let clipped (cap : Nat) := w.map (capSquaredExponent cap)
  let capTwo := fun k => capSquaredExponent 2 (r k).signedCopies
  have opts (k : Fin 7) := clipped_choices (r k) i j k (bounds k)
  have enumerated : clipped 2 ∈ pairCapTwo i j :=
    List.mem_map.mpr ⟨capTwo,mem_sevenSquaredExponentTemplates _ _ (fun k => (opts k).1),rfl⟩
  have extend : (clipped 2).map extendLongExponent = clipped 3 := by
    change (List.ofFn capTwo).map extendLongExponent =
      List.ofFn (fun k => capSquaredExponent 3 (r k).signedCopies)
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => (opts k).2)
  have alt : Alternating a [b,c,d,e,f,g] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) (.next (by simp [hf,hg]) .last)))))
  have thin : sevenSquaredPackedBandReject 2 (clipped 2) = false :=
    sevenSquaredPackedBandReject_eq_false_of_unitJones 2 v a b c d e f g alt
      ha hb hc hd he hf hg positive factor unit
  have middle : sevenSquaredPackedBandReject 4 (clipped 3) = false :=
    sevenSquaredPackedBandReject_eq_false_of_unitJones 4 v a b c d e f g alt
      ha hb hc hd he hf hg positive factor unit
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨clipped 2,List.mem_filter.mpr ⟨enumerated,by simp [thin]⟩,extend⟩,?_⟩
  change (!sevenSquaredPackedBandReject 4 (clipped 3)) = true
  simp [middle]

/-- The two-band certificate excludes the given pair of single-square positions
when all five other runs have at least three squares. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_pair_check
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (i j : Fin 7)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies)
    (checked : sevenFiveLongPairCheck i j = true) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have mem := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor i j bounds unit
  obtain ⟨mapped,middle⟩ := List.mem_filter.mp mem
  obtain ⟨w,thinMem,extend⟩ := List.mem_map.mp mapped
  obtain ⟨enumerated,thin⟩ := List.mem_filter.mp thinMem
  rw [← extend] at middle
  have hit := List.all_eq_true.mp checked _ enumerated
  change (sevenSquaredPackedBandReject 2 w ||
    sevenSquaredPackedBandReject 4 (w.map extendLongExponent)) = true at hit
  simp_all

end Jones.TL₄.FoldKernelTransfer
