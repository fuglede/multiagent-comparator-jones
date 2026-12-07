import Proofs.FourStrandSquaredSevenPositionCycle

/-! Lift the finite checks to the two alternating orders of seven runs. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem copies_abs (r : KernelRun) : r.signedCopies.natAbs = r.copies := by
  cases r with
  | mk side sign copies => cases sign <;> simp [KernelRun.signedCopies, Sign.exponent]

private theorem length_three_sorted (xs : List (Fin 7)) (length : xs.length = 3)
    (sorted : xs.Pairwise (· < ·)) :
    ∃ i j k : Fin 7, xs = [i,j,k] ∧ i.val < j.val ∧ j.val < k.val := by
  obtain _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩ := xs
  all_goals simp at length
  subst tail
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies] at sorted
  exact ⟨i,j,k,rfl,sorted.1.1,sorted.2.1.1⟩

private theorem exactThreePositions (a b c d e f g : KernelRun)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3) :
    let w := sevenSquaredSignedExponents a b c d e f g
    ∃ i j k : Fin 7, i.val < j.val ∧ j.val < k.val ∧
      (∀ h, 2 < (w h).natAbs ↔ h=i ∨ h=j ∨ h=k) := by
  let w := sevenSquaredSignedExponents a b c d e f g
  let raw (h : Fin 7) := ([a,b,c,d,e,f,g] : List KernelRun)[h.val]'(by simp)
  have absolute : ∀ h, (w h).natAbs = (raw h).copies := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨copies_abs a,copies_abs b,copies_abs c,copies_abs d,copies_abs e,copies_abs f,copies_abs g,trivial⟩
  let pos := (List.finRange 7).filter fun h => 2 < (w h).natAbs
  have mapped : (List.finRange 7).map raw = [a,b,c,d,e,f,g] := rfl
  have length : pos.length = 3 := by
    change ((List.finRange 7).filter fun h => 2 < (w h).natAbs).length = 3
    rw [← mapped,List.filter_map,List.length_map] at count
    simp only [absolute]
    exact count
  have sorted : pos.Pairwise (· < ·) := (List.pairwise_lt_finRange 7).filter _
  obtain ⟨i,j,k,eq,ij,jk⟩ := length_three_sorted pos length sorted
  refine ⟨i,j,k,ij,jk,?_⟩
  intro h
  have mem : h ∈ pos ↔ 2 < (w h).natAbs := by simp [pos]
  rw [← mem,eq]
  simp

/-- The nineteen position triples up to reversal and duality of the
first six runs. Positions are numbered from zero. -/
def sevenThreeLongRepresentatives : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4),
   (0,2,5), (0,2,6), (0,3,4), (0,3,6), (0,4,6), (0,5,6), (1,2,3),
   (1,2,4), (1,2,6), (1,3,6), (1,4,6), (2,3,6)]

private def dualPosition (i : Fin 7) : Fin 7 :=
  if i.val < 6 then ⟨5-i.val,by omega⟩ else 6

private def dualTriple (i j k : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if k=6 then (dualPosition j,dualPosition i,6) else (dualPosition k,dualPosition j,dualPosition i)

/-- Every checked representative gives an ordered triple of positions. -/
theorem sevenThreeLongRepresentative_ordered (i j k : Fin 7) (mem : (i,j,k) ∈ sevenThreeLongRepresentatives) :
    i.val < j.val ∧ j.val < k.val := by
  revert i j k
  decide +kernel

private theorem representative_cover (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val) :
    (i,j,k) ∈ sevenThreeLongRepresentatives ∨ dualTriple i j k ∈ sevenThreeLongRepresentatives := by
  revert i j k
  decide +kernel

private theorem dual_w_abs (a b c d e f g : KernelRun) :
    ∀ h : Fin 7, (sevenSquaredSignedExponents f.dual e.dual d.dual c.dual b.dual a.dual g h).natAbs =
      (sevenSquaredSignedExponents a b c d e f g (dualPosition h)).natAbs := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  change f.dual.signedCopies.natAbs = f.signedCopies.natAbs ∧
    e.dual.signedCopies.natAbs = e.signedCopies.natAbs ∧
    d.dual.signedCopies.natAbs = d.signedCopies.natAbs ∧
    c.dual.signedCopies.natAbs = c.signedCopies.natAbs ∧
    b.dual.signedCopies.natAbs = b.signedCopies.natAbs ∧
    a.dual.signedCopies.natAbs = a.signedCopies.natAbs ∧ g.signedCopies.natAbs = g.signedCopies.natAbs ∧ True
  simp [KernelRun.dual_signedCopies,Int.natAbs_neg]

private theorem dualTriple_members (i j k h : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val) :
    dualPosition h=i ∨ dualPosition h=j ∨ dualPosition h=k ↔
      h=(dualTriple i j k).1 ∨ h=(dualTriple i j k).2.1 ∨ h=(dualTriple i j k).2.2 := by
  revert i j k h
  decide +kernel

/-- The first-to-first Jones obstruction at an ordered triple of longer positions. -/
def SevenThreeLongExclusion (i j k : Fin 7) : Prop :=
  ∀ (v : BraidWord 3) (a b c d e f g : KernelRun),
    a.second = false → b.second = true → c.second = false →
    d.second = true → e.second = false → f.second = true → g.second = false →
    (∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies) →
    (2 < (sevenSquaredSignedExponents a b c d e f g i).natAbs ∧
      2 < (sevenSquaredSignedExponents a b c d e f g j).natAbs ∧
      2 < (sevenSquaredSignedExponents a b c d e f g k).natAbs) →
    (∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2) →
    ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]) →
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient

/-- Reuse an existing derivative certificate as a positional obstruction. -/
theorem SevenThreeLongExclusion.of_derivative_check (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : sevenThreeLongSlice i j k = true) : SevenThreeLongExclusion i j k := by
  intro v a b c d e f g ha hb hc hd he hf hg positive long short factor
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_slice v a b c d e f g
    ha hb hc hd he hf hg positive i j k ij jk verified long short factor

private theorem first_not_unit_at
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j k : Fin 7) (verified : SevenThreeLongExclusion i j k)
    (longAt : ∀ h, 2 < (sevenSquaredSignedExponents a b c d e f g h).natAbs ↔ h=i ∨ h=j ∨ h=k)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  obtain ⟨long,short⟩ := sevenSquaredLongPositions_bounds _ i j k longAt
  exact verified v a b c d e f g ha hb hc hd he hf hg positive long short factor

private theorem first_not_unit
    (verified : ∀ i j k : Fin 7, (i,j,k) ∈ sevenThreeLongRepresentatives → SevenThreeLongExclusion i j k)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  obtain ⟨i,j,k,ij,jk,longAt⟩ := exactThreePositions a b c d e f g count
  rcases representative_cover i j k ij jk with direct | reflected
  · exact first_not_unit_at v a b c d e f g ha hb hc hd he hf hg positive
      i j k (verified i j k direct) longAt factor
  · intro unit
    let reflectedSeed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
    have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
    have reflectedPositive : ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g], 0 < r.copies := by
      intro r mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact positive f (by simp)
      · exact positive e (by simp)
      · exact positive d (by simp)
      · exact positive c (by simp)
      · exact positive b (by simp)
      · exact positive a (by simp)
      · exact positive r (by simp)
    let t := dualTriple i j k
    have reflectedLong (h : Fin 7) :
        2 < (sevenSquaredSignedExponents f.dual e.dual d.dual c.dual b.dual a.dual g h).natAbs ↔
          h=t.1 ∨ h=t.2.1 ∨ h=t.2.2 := by
      rw [dual_w_abs, longAt]
      exact dualTriple_members i j k h ij jk
    exact first_not_unit_at reflectedSeed f.dual e.dual d.dual c.dual b.dual a.dual g
      (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
      (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
      reflectedPositive t.1 t.2.1 t.2.2 (verified t.1 t.2.1 t.2.2 reflected)
      reflectedLong rfl reflectedUnit

private theorem second_not_unit
    (verified : ∀ i j k : Fin 7, (i,j,k) ∈ sevenThreeLongRepresentatives → SevenThreeLongExclusion i j k)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true) (hf : f.second = false) (hg : g.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let final : KernelRun := ⟨false,a.sign.flip,a.copies⟩
  let body := [b,c,d,e,f,g]
  let seed := squaredRunsSeed (body++[final])
  have cycled := squared_second_seven_unitJones_cycle v a b c d e f g ha factor unit
  have cycledPositive : ∀ r ∈ body++[final], 0 < r.copies := by
    intro r mem
    rcases List.mem_append.mp mem with tail | last
    · exact positive r (List.mem_cons_of_mem _ tail)
    · have eq : r=final := by simpa using last
      rw [eq]
      exact positive a (by simp)
  have oneRun : ([final].filter fun r => 2 < r.copies).length = ([a].filter fun r => 2 < r.copies).length := by
    by_cases long : 2<a.copies <;> simp [final,long]
  have cycledCount : ((body++[final]).filter fun r => 2 < r.copies).length = 3 := by
    change (([a]++body).filter fun r => 2 < r.copies).length = 3 at count
    simp only [List.filter_append,List.length_append] at count ⊢
    omega
  exact first_not_unit verified seed b c d e f g final
    hb hc hd he hf hg rfl cycledPositive cycledCount rfl cycled

private theorem other_side {a b : Bool} (different : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Positional obstructions for the nineteen representative triples suffice
for either alternating generator order. The proofs may use different checks. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_exclusions
    (verified : ∀ i j k : Fin 7, (i,j,k) ∈ sevenThreeLongRepresentatives → SevenThreeLongExclusion i j k)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  cases alt with
  | next ab alt =>
    cases alt with
    | next bc alt =>
      cases alt with
      | next cd alt =>
        cases alt with
        | next de alt =>
          cases alt with
          | next ef alt =>
            cases alt with
            | next fg _ =>
              have hb : b.second = !a.second := other_side ab
              have hc : c.second = a.second := by rw [other_side bc,hb,Bool.not_not]
              have hd : d.second = !a.second := by rw [other_side cd,hc]
              have he : e.second = a.second := by rw [other_side de,hd,Bool.not_not]
              have hf : f.second = !a.second := by rw [other_side ef,he]
              have hg : g.second = a.second := by rw [other_side fg,hf,Bool.not_not]
              cases ha : a.second
              · exact first_not_unit verified v a b c d e f g
                  ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) positive count factor
              · exact second_not_unit verified v a b c d e f g
                  ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) positive count factor

/-- The nineteen derivative certificates suffice for either alternating generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_representatives
    (verified : ∀ i j k : Fin 7, (i,j,k) ∈ sevenThreeLongRepresentatives → sevenThreeLongSlice i j k = true)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_exclusions
    (fun i j k mem => let ⟨ij,jk⟩ := sevenThreeLongRepresentative_ordered i j k mem
      SevenThreeLongExclusion.of_derivative_check i j k ij jk (verified i j k mem))
    v a b c d e f g alt positive count factor

/-- The three-long-run checks suffice for either alternating generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_certificate
    (verified : ∀ i j k : Fin 7, i.val < j.val → j.val < k.val → sevenThreeLongSlice i j k = true)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_representatives
    (fun i j k mem => let ⟨ij,jk⟩ := sevenThreeLongRepresentative_ordered i j k mem; verified i j k ij jk)
    v a b c d e f g alt positive count factor

end Jones.TL₄.FoldKernelTransfer
