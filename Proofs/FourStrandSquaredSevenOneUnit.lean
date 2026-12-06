import Proofs.FourStrandSquaredSevenSixLongDetection

/-! A staged packed-band check for seven squared runs with one single square. -/

namespace Jones.TL₄.FoldKernelTransfer

private def signedRun (second : Bool) (n : Int) : KernelRun :=
  ⟨second, if n < 0 then .negative else .positive, n.natAbs⟩

private theorem signedRun_recovers (r : KernelRun) (positive : 0 < r.copies) :
    signedRun r.second r.signedCopies = r := by
  obtain ⟨side,sign,n⟩ := r
  change 0 < n at positive
  have nonneg : 0 ≤ (n:Int) := by omega
  cases sign <;> simp [signedRun,KernelRun.signedCopies,Sign.exponent,positive,Int.not_lt_of_ge nonneg]

private theorem signedAbs (r : KernelRun) : r.signedCopies.natAbs = r.copies := by
  obtain ⟨side,sign,n⟩ := r
  cases sign <;> simp [KernelRun.signedCopies,Sign.exponent]

/-- Run a packed-band test on the seven signed exponents in first-to-first order. -/
def sevenSquaredPackedBandReject (width : Nat) : List Int → Bool
  | [a,b,c,d,e,f,g] =>
    squaredForwardPackedBandRejectAt width (signedRun false a)
      [signedRun true b, signedRun false c, signedRun true d, signedRun false e, signedRun true f, signedRun false g]
  | _ => false

private def liftExponent (cap : Nat) (n : Int) : List Int :=
  if n.natAbs = cap then [n, if n < 0 then n-1 else n+1] else [n]

private def refineShape (cap : Nat) : List Int → List (List Int)
  | [] => [[]]
  | n::rest => (liftExponent cap n).flatMap fun exponent =>
      (refineShape cap rest).map (exponent::·)

private def longCount (w : List Int) : Nat := (w.filter fun n => 2 < n.natAbs).length

private def oneUnitChoices (h : Fin 7) (sign : Sign) (i : Fin 7) : List Int :=
  if i = h then [sign.exponent] else [-2,2]

private def oneUnitCapTwo (h : Fin 7) (sign : Sign) : List (List Int) :=
  (sevenSquaredExponentTemplates (oneUnitChoices h sign)).map List.ofFn

/-- Candidates surviving the two-coefficient band. -/
def sevenOneUnitThin (h : Fin 7) (sign : Sign) : List (List Int) :=
  (oneUnitCapTwo h sign).filter fun w => !sevenSquaredPackedBandReject 2 w

/-- Refine the thin survivors to cap three and retain only those with
four or five longer runs passing the four-coefficient band. -/
def sevenOneUnitMiddle (thin : List (List Int)) : List (List Int) :=
  (thin.flatMap (refineShape 2)).filter fun w =>
    (longCount w == 4 || longCount w == 5) && !sevenSquaredPackedBandReject 4 w

/-- Test the six-coefficient band on all cap-four refinements. -/
def sevenOneUnitWideCheck (middle : List (List Int)) : Bool :=
  (middle.flatMap (refineShape 3)).all (sevenSquaredPackedBandReject 6)

private theorem clipped_mem_lift (cap : Nat) (positive : 0 < cap) (x : Int) :
    capSquaredExponent (cap+1) x ∈ liftExponent cap (capSquaredExponent cap x) := by
  let c : Int := cap
  have cpos : 0 < c := by omega
  have next : ((cap+1 : Nat):Int) = c+1 := by simp [c]
  by_cases low : x ≤ -c
  · have old : capSquaredExponent cap x = -c := by
      change max (-c) (min x c) = -c
      rw [Int.min_eq_left (by omega),Int.max_eq_left low]
    have abs : (-c).natAbs = cap := by simp [c]
    by_cases lower : x ≤ -c-1
    · have new : capSquaredExponent (cap+1) x = -c-1 := by
        unfold capSquaredExponent
        rw [next,Int.min_eq_left (by omega),Int.max_eq_left (by omega)]
        omega
      have neg : -c < 0 := by omega
      rw [old,new,liftExponent,ite_eq_left abs,ite_eq_left neg]
      simp
    · have new : capSquaredExponent (cap+1) x = -c := by
        unfold capSquaredExponent
        rw [next,Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
        omega
      simp [liftExponent,old,new,abs]
  · by_cases high : c ≤ x
    · have old : capSquaredExponent cap x = c := by
        change max (-c) (min x c) = c
        rw [Int.min_eq_right high,Int.max_eq_right (by omega)]
      have abs : c.natAbs = cap := by simp [c]
      by_cases higher : c+1 ≤ x
      · have new : capSquaredExponent (cap+1) x = c+1 := by
          unfold capSquaredExponent
          rw [next,Int.min_eq_right higher,Int.max_eq_right (by omega)]
        simp [liftExponent,old,new,abs,show ¬c < 0 by omega]
      · have new : capSquaredExponent (cap+1) x = c := by
          unfold capSquaredExponent
          rw [next,Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
          omega
        simp [liftExponent,old,new,abs]
    · have old : capSquaredExponent cap x = x := by
        change max (-c) (min x c) = x
        rw [Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
      have new : capSquaredExponent (cap+1) x = x := by
        unfold capSquaredExponent
        rw [next,Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
      by_cases boundary : x.natAbs = cap <;> simp [liftExponent,old,new,boundary]

private theorem map_clipped_mem_refine (cap : Nat) (positive : 0 < cap) (word : List Int) :
    word.map (capSquaredExponent (cap+1)) ∈ refineShape cap (word.map (capSquaredExponent cap)) := by
  induction word with
  | nil => simp [refineShape]
  | cons n rest ih =>
    change capSquaredExponent (cap+1) n :: _ ∈
      (liftExponent cap (capSquaredExponent cap n)).flatMap fun exponent =>
        (refineShape cap (rest.map (capSquaredExponent cap))).map (exponent::·)
    exact List.mem_flatMap.mpr ⟨_,clipped_mem_lift cap positive n,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

private theorem cap_run_eq_signed (r : KernelRun) (cap : Nat) (positive : 0 < r.copies)
    (capPos : 0 < cap) :
    signedRun r.second (capSquaredExponent cap r.signedCopies) = r.capCopies cap := by
  have uncapped : (r.capCopies cap).second = r.second := rfl
  rw [← KernelRun.capCopies_signedCopies,← uncapped]
  apply signedRun_recovers
  change 0 < min r.copies cap
  omega

/-- Unit Jones forces the corresponding capped packed-band test to pass. -/
theorem sevenSquaredPackedBandReject_eq_false_of_unitJones (width : Nat)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    sevenSquaredPackedBandReject width (([a,b,c,d,e,f,g].map KernelRun.signedCopies).map
      (capSquaredExponent ((width+3)/2))) = false := by
  let cap := (width+3)/2
  have capPos : 0 < cap := by dsimp [cap]; omega
  have decode (r : KernelRun) (side : Bool) (hs : r.second = side) (mem : r ∈ [a,b,c,d,e,f,g]) :
      signedRun side (capSquaredExponent cap r.signedCopies) = r.capCopies cap := hs ▸
    cap_run_eq_signed r cap (positive r mem) capPos
  change squaredForwardPackedBandRejectAt width
    (signedRun false (capSquaredExponent cap a.signedCopies))
    [signedRun true (capSquaredExponent cap b.signedCopies),
     signedRun false (capSquaredExponent cap c.signedCopies),
     signedRun true (capSquaredExponent cap d.signedCopies),
     signedRun false (capSquaredExponent cap e.signedCopies),
     signedRun true (capSquaredExponent cap f.signedCopies),
     signedRun false (capSquaredExponent cap g.signedCopies)] = false
  rw [decode a false ha (by simp), decode b true hb (by simp), decode c false hc (by simp),
      decode d true hd (by simp), decode e false he (by simp), decode f true hf (by simp),
      decode g false hg (by simp)]
  exact squaredForwardPackedBandRejectAt_eq_false_of_unitJones width v a [b,c,d,e,f,g] alt ha positive factor unit

private theorem unique_of_length_one {α : Type} (l : List α) (len : l.length = 1)
    (x y : α) (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => simp at hx
  | cons head tail =>
    have empty : tail = [] := List.length_eq_zero_iff.mp (by
      change tail.length+1 = 1 at len
      omega)
    simp [empty] at hx hy
    exact hx.trans hy.symm

/-- The three band certificates exclude seven runs with exactly one
single square and four or five longer runs. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_oneUnit_checks
    (thin middle : Fin 7 → Sign → List (List Int))
    (thinChecked : ∀ h : Fin 7, h.val < 6 → ∀ sign, sevenOneUnitThin h sign = thin h sign)
    (middleChecked : ∀ h : Fin 7, h.val < 6 → ∀ sign, sevenOneUnitMiddle (thin h sign) = middle h sign)
    (wideChecked : ∀ h : Fin 7, h.val < 6 → ∀ sign, sevenOneUnitWideCheck (middle h sign) = true)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (single : ([a,b,c,d,e,f,g].filter fun s => s.copies == 1).length = 1)
    (many : let count := ([a,b,c,d,e,f,g].filter fun s => 2 < s.copies).length
      count = 4 ∨ count = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let r := fun i : Fin 7 => (#v[a,b,c,d,e,f,g])[i.val]
  let runs := [a,b,c,d,e,f,g]
  let word := runs.map KernelRun.signedCopies
  let clipped (cap : Nat) := word.map (capSquaredExponent cap)
  have mapRuns : (List.finRange 7).map r = runs := rfl
  have indexed : ((List.finRange 7).filter fun i => (r i).copies == 1).length = 1 := by
    rw [← List.length_map r]
    change (List.map r ((List.finRange 7).filter ((fun s : KernelRun => s.copies == 1) ∘ r))).length = 1
    rw [← List.filter_map,mapRuns]
    exact single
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
  have hm : h ∈ (List.finRange 7).filter (fun i => (r i).copies == 1) :=
    List.mem_filter.mpr ⟨List.mem_finRange h,by simp [hRun,one]⟩
  have others (i : Fin 7) (distinct : i ≠ h) : 2 ≤ (r i).copies := by
    have memR : r i ∈ runs := by
      rw [← mapRuns]
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have pos := positive (r i) memR
    have notOne : (r i).copies ≠ 1 := by
      intro one
      have im : i ∈ (List.finRange 7).filter (fun j => (r j).copies == 1) :=
        List.mem_filter.mpr ⟨List.mem_finRange i,by simp [one]⟩
      exact distinct (unique_of_length_one _ indexed i h im hm)
    omega
  let cappedTwo := fun i : Fin 7 => capSquaredExponent 2 (r i).signedCopies
  have shapeEq : List.ofFn cappedTwo = clipped 2 := rfl
  have pointwise (i : Fin 7) : cappedTwo i ∈ oneUnitChoices h s.sign i := by
    change capSquaredExponent 2 (r i).signedCopies ∈ oneUnitChoices h s.sign i
    rw [← KernelRun.capCopies_signedCopies]
    by_cases equal : i = h
    · subst i
      rw [hRun,oneUnitChoices,ite_eq_left rfl]
      have oneCopy : (s.capCopies 2).copies = 1 := by simp [KernelRun.capCopies,one]
      change s.sign.exponent * ((s.capCopies 2).copies:Int) ∈ [s.sign.exponent]
      simp [oneCopy]
    · have twoCopies : ((r i).capCopies 2).copies = 2 := Nat.min_eq_right (others i equal)
      rw [oneUnitChoices,ite_eq_right equal]
      change (r i).sign.exponent * (((r i).capCopies 2).copies:Int) ∈ [-2,2]
      rw [twoCopies]
      cases (r i).sign <;> simp [Sign.exponent]
  have firstMem : clipped 2 ∈ oneUnitCapTwo h s.sign :=
    List.mem_map.mpr ⟨cappedTwo,mem_sevenSquaredExponentTemplates _ _ pointwise,shapeEq⟩
  have noThin : sevenSquaredPackedBandReject 2 (clipped 2) = false :=
    sevenSquaredPackedBandReject_eq_false_of_unitJones 2 v a b c d e f g alt ha hb hc hd he hf hg positive factor unit
  have thinMem : clipped 2 ∈ thin h s.sign := by
    rw [← thinChecked h hPrefix s.sign]
    exact List.mem_filter.mpr ⟨firstMem,by simp [noThin]⟩
  have count : longCount (clipped 3) = (runs.filter fun r => 2 < r.copies).length := by
    unfold longCount clipped word
    rw [List.map_map,List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro s _
    change decide (2 < (capSquaredExponent 3 s.signedCopies).natAbs) = decide (2 < s.copies)
    rw [← KernelRun.capCopies_signedCopies,signedAbs]
    by_cases long : 2 < s.copies
    · have capCopies : (s.capCopies 3).copies = 3 := Nat.min_eq_right (by omega)
      simp [capCopies,long]
    · have capCopies : (s.capCopies 3).copies = s.copies := Nat.min_eq_left (by omega)
      simp [capCopies,long]
  have rightCount : (longCount (clipped 3) == 4 || longCount (clipped 3) == 5) = true := by
    rw [count]
    rcases many with h | h <;> simp [runs,h]
  have noMiddle : sevenSquaredPackedBandReject 4 (clipped 3) = false :=
    sevenSquaredPackedBandReject_eq_false_of_unitJones 4 v a b c d e f g alt ha hb hc hd he hf hg positive factor unit
  have midMem : clipped 3 ∈ middle h s.sign := by
    rw [← middleChecked h hPrefix s.sign]
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨clipped 2,thinMem,map_clipped_mem_refine 2 (by decide) word⟩,
      by simp [rightCount,noMiddle]⟩
  have wideMem : clipped 4 ∈ (middle h s.sign).flatMap (refineShape 3) :=
    List.mem_flatMap.mpr ⟨clipped 3,midMem,map_clipped_mem_refine 3 (by decide) word⟩
  have hit := List.all_eq_true.mp (wideChecked h hPrefix s.sign) _ wideMem
  have noWide : sevenSquaredPackedBandReject 6 (clipped 4) = false :=
    sevenSquaredPackedBandReject_eq_false_of_unitJones 6 v a b c d e f g alt ha hb hc hd he hf hg positive factor unit
  exact Bool.noConfusion (hit.symm.trans noWide)

end Jones.TL₄.FoldKernelTransfer
