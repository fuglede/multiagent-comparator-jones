import Proofs.BarNatanMarkovFiltration
import Proofs.LaurentFirstMoment

/-!
# First moment of a Bar–Natan degree pairing

For unit Jones coefficients, the surviving quantum degree equals the
sum of the paired quantum increases weighted by source parity.
-/

namespace Jones.Khovanov.Reduction

open Pivot SparseLaurent

private def pairPolynomial (pairs : List QuantumPair) : Polynomial :=
  pairs.flatMap fun p =>
    [(p.source.2, paritySign p.source.1), (p.target.2, -paritySign p.source.1)]

private theorem pairPolynomial_coefficient (pairs : List QuantumPair) (q : Int) :
    coefficient (pairPolynomial pairs) q = (pairs.map fun p => p.eulerContribution q).sum := by
  induction pairs with
  | nil => rfl
  | cons p tail ih =>
    have step : coefficient (pairPolynomial (p :: tail)) q =
        (if q = p.source.2 then paritySign p.source.1 else 0) +
        (if q = p.target.2 then -paritySign p.source.1 else 0) +
        coefficient (pairPolynomial tail) q := by
      simp [pairPolynomial, coefficient, Int.add_assoc]
    rw [step,ih]
    simp only [List.map_cons,List.sum_cons, QuantumPair.eulerContribution]
    simp only [show (q = p.source.2) ↔ (p.source.2 = q) from eq_comm,
      show (q = p.target.2) ↔ (p.target.2 = q) from eq_comm]
    split <;> split <;> simp [Int.mul_sub] <;> omega

private def weightedGap (p : QuantumPair) : Int :=
  paritySign p.source.1 * (p.target.2 - p.source.2)

private theorem pairPolynomial_moment (pairs : List QuantumPair) :
    firstMoment (pairPolynomial pairs) = -(pairs.map weightedGap).sum := by
  induction pairs with
  | nil => rfl
  | cons p tail ih =>
    have step : firstMoment (pairPolynomial (p :: tail)) =
        paritySign p.source.1 * p.source.2 + -paritySign p.source.1 * p.target.2 +
          firstMoment (pairPolynomial tail) := by
      simp [firstMoment,weightedSum,pairPolynomial,Int.add_assoc]
    rw [step,ih]
    simp only [List.map_cons,List.sum_cons,weightedGap]
    grind

/-- In a unit-Jones degree pairing, the surviving quantum degree is the
signed sum of the quantum increases of all pairs. -/
theorem unit_jones_pairing_first_moment (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) :
    survivor = (pairs.map fun p => paritySign p.source.1 * (p.target.2 - p.source.2)).sum := by
  let poly := (survivor,1) :: pairPolynomial pairs
  have coefficients : coefficient poly = coefficient [(0,1)] := by
    funext q
    change (if q = survivor then 1 else 0) + coefficient (pairPolynomial pairs) q =
      coefficient [(0,1)] q
    rw [pairPolynomial_coefficient,unit_jones_pairing_balance b unit shape]
    simp [coefficient, oneCoefficient, eq_comm] <;> omega
  have moment := firstMoment_congr coefficients
  change 1 * survivor + firstMoment (pairPolynomial pairs) = firstMoment [(0,1)] at moment
  simp [pairPolynomial_moment] at moment
  change survivor = (pairs.map weightedGap).sum
  omega

/-- The canonical knot pairing realizes the first-moment identity at
its actual filtration threshold. -/
theorem canonical_first_moment (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ (survivor : Int) (pairs : List QuantumPair),
      (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees) ∧
      (∀ r, canonicalClassAbove b r ↔ r ≤ survivor) ∧
      survivor = (pairs.map fun p => paritySign p.source.1 * (p.target.2-p.source.2)).sum := by
  obtain ⟨survivor,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  exact ⟨survivor,pairs,shape,filtration,unit_jones_pairing_first_moment b unit shape⟩

/-- Every common divisor of the quantum increases divides the surviving
quantum degree of a unit-Jones pairing. -/
theorem canonical_dvd_of_pair_gaps (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (d : Int) (divides : ∀ p ∈ pairs, d ∣ p.target.2 - p.source.2) : d ∣ survivor := by
  have moment := unit_jones_pairing_first_moment b unit shape
  rw [moment]
  clear moment shape
  induction pairs with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons,List.sum_cons]
    obtain ⟨k,hk⟩ := divides p List.mem_cons_self
    obtain ⟨l,hl⟩ := ih (fun r hr => divides r (List.mem_cons_of_mem p hr))
    refine ⟨paritySign p.source.1 * k + l, ?_⟩
    rw [hk,hl]
    grind

private theorem sign_cases (i : Int) : paritySign i = 1 ∨ paritySign i = -1 := by
  unfold paritySign
  split <;> simp

private theorem weightedGap_congruent (p : QuantumPair) (gap : Int)
    (congruent : 2*gap ∣ p.target.2 - p.source.2 - gap) :
    2*gap ∣ weightedGap p - gap := by
  obtain ⟨k, hk⟩ := congruent
  rcases sign_cases p.source.1 with sign | sign
  · exact ⟨k, by simpa [weightedGap,sign] using hk⟩
  · refine ⟨-k-1, ?_⟩
    have eq : p.target.2 - p.source.2 = gap + (2*gap)*k := by omega
    rw [weightedGap,sign,eq]
    grind

private theorem weightedGap_sum_congruent (pairs : List QuantumPair) (gap : Int)
    (congruent : ∀ p ∈ pairs, 2*gap ∣ p.target.2 - p.source.2 - gap) :
    2*gap ∣ (pairs.map weightedGap).sum - gap * (pairs.length : Int) := by
  induction pairs with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨k,hk⟩ := weightedGap_congruent p gap (congruent p List.mem_cons_self)
    obtain ⟨l,hl⟩ := ih (fun r hr => congruent r (List.mem_cons_of_mem p hr))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    refine ⟨k+l, ?_⟩
    have head : weightedGap p = gap + (2*gap)*k := by omega
    have rest : (tail.map weightedGap).sum = gap * (tail.length : Int) + (2*gap)*l := by omega
    rw [head,rest]
    grind

/-- If every increase is an odd multiple of `gap`, the surviving
quantum degree is congruent to `gap` times the pair count modulo `2*gap`. -/
theorem canonical_congruence_of_odd_gap_multiples (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient) {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (gap : Int) (congruent : ∀ p ∈ pairs, 2*gap ∣ p.target.2 - p.source.2 - gap) :
    2*gap ∣ survivor - gap * (pairs.length : Int) := by
  have moment := unit_jones_pairing_first_moment b unit shape
  change survivor = (pairs.map weightedGap).sum at moment
  rw [moment]
  exact weightedGap_sum_congruent pairs gap congruent

private theorem pair_length (pairs : List QuantumPair) :
    (pairs.flatMap QuantumPair.degrees).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p tail ih => simp [QuantumPair.degrees,ih]; omega

/-- At survivor zero, odd multiples of one common positive gap force
ordinary reduced rank one modulo four. -/
theorem rank_mod_four_of_odd_gap_multiples (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient) {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,0) :: pairs.flatMap QuantumPair.degrees))
    (gap : Int) (positive : 0 < gap)
    (congruent : ∀ p ∈ pairs, 2*gap ∣ p.target.2 - p.source.2 - gap) :
    (homologyDegrees b).length % 4 = 1 := by
  obtain ⟨k,hk⟩ := canonical_congruence_of_odd_gap_multiples b unit shape gap congruent
  have factors : gap * -(pairs.length : Int) = gap * (2*k) := by grind
  have even := Int.eq_of_mul_eq_mul_left (by omega : gap ≠ 0) factors
  have size := shape.length_eq
  rw [List.length_cons,pair_length] at size
  omega

/-- With a common quantum increase, the rank is one modulo four at
canonical degree zero. -/
theorem rank_mod_four_of_uniform_gap (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,0) :: pairs.flatMap QuantumPair.degrees))
    (gap : Int) (positive : 0 < gap)
    (common : ∀ p ∈ pairs, p.target.2 - p.source.2 = gap) :
    (homologyDegrees b).length % 4 = 1 := by
  exact rank_mod_four_of_odd_gap_multiples b unit shape gap positive
    (fun p hp => by simp [common p hp])

private theorem survivor_outside_of_odd_gap_multiples (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient) {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (rank : (homologyDegrees b).length % 4 = 3) (gap : Int) (positive : 0 < gap)
    (congruent : ∀ p ∈ pairs, 2*gap ∣ p.target.2 - p.source.2 - gap) :
    survivor ≤ -gap ∨ gap ≤ survivor := by
  obtain ⟨k,hk⟩ := canonical_congruence_of_odd_gap_multiples b unit shape gap congruent
  have size := shape.length_eq
  rw [List.length_cons,pair_length] at size
  let multiplier := (pairs.length : Int) + 2*k
  have odd : multiplier % 2 = 1 := by dsimp [multiplier]; omega
  have factor : survivor = gap * multiplier := by dsimp [multiplier]; grind
  by_cases positiveMultiplier : 1 ≤ multiplier
  · right
    rw [factor]
    simpa using Int.mul_le_mul_of_nonneg_left positiveMultiplier (by omega : 0 ≤ gap)
  · left
    rw [factor]
    have negativeMultiplier : multiplier ≤ -1 := by omega
    simpa using Int.mul_le_mul_of_nonneg_left negativeMultiplier (by omega : 0 ≤ gap)

/-- A degree table with rank three modulo four and all eligible paired
increases odd multiples of `gap` certifies that a unit-Jones knot has
canonical filtration level of magnitude at least `gap`. -/
theorem canonical_level_outside_of_odd_gap_multiples (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length % 4 = 3)
    (gap : Int) (positive : 0 < gap)
    (support : ∀ a ∈ homologyDegrees b, ∀ c ∈ homologyDegrees b,
      c.1 = a.1 + 1 → a.2 + 2 ≤ c.2 → 2*gap ∣ c.2-a.2-gap) :
    ∃ survivor : Int, (∀ q, canonicalClassAbove b q ↔ q ≤ survivor) ∧
      (survivor ≤ -gap ∨ gap ≤ survivor) := by
  obtain ⟨survivor,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  refine ⟨survivor,filtration,survivor_outside_of_odd_gap_multiples b unit shape rank gap positive ?_⟩
  intro p hp
  have member (g : Int × Int) (hg : g ∈ p.degrees) : g ∈ homologyDegrees b :=
    shape.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,hg⟩))
  exact support p.source (member _ (by simp [QuantumPair.degrees]))
    p.target (member _ (by simp [QuantumPair.degrees])) p.adjacent p.quantumRise

/-- The same ordinary-degree condition rules out Markov equivalence to
the unknot. -/
theorem nontrivial_of_odd_gap_multiples_support (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length % 4 = 3)
    (gap : Int) (positive : 0 < gap)
    (support : ∀ a ∈ homologyDegrees b, ∀ c ∈ homologyDegrees b,
      c.1 = a.1 + 1 → a.2 + 2 ≤ c.2 → 2*gap ∣ c.2-a.2-gap) : ¬ IsUnknot b := by
  intro trivial
  obtain ⟨survivor,filtration,outside⟩ :=
    canonical_level_outside_of_odd_gap_multiples b knot unit rank gap positive support
  have atZero := ((filtration 0).mp ((canonicalClassAbove_of_isUnknot trivial 0).mpr (Int.le_refl _)))
  have atSurvivor := ((canonicalClassAbove_of_isUnknot trivial survivor).mp
    ((filtration survivor).mpr (Int.le_refl _)))
  omega

/-- A degree pairing with one common positive quantum increase certifies
nontriviality if the rank is three modulo four and the Jones polynomial
is one. -/
theorem nontrivial_of_uniform_gap_rank (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (threshold : ∀ r, canonicalClassAbove b r ↔ r ≤ survivor)
    (gap : Int) (positive : 0 < gap)
    (common : ∀ p ∈ pairs, p.target.2 - p.source.2 = gap)
    (rank : (homologyDegrees b).length % 4 = 3) : ¬ IsUnknot b := by
  intro trivial
  have bound : ∀ r : Int, r ≤ survivor ↔ r ≤ 0 :=
    fun r => (threshold r).symm.trans (canonicalClassAbove_of_isUnknot trivial r)
  have eq : survivor = 0 :=
    Int.le_antisymm ((bound survivor).mp (Int.le_refl _)) ((bound 0).mpr (Int.le_refl _))
  subst survivor
  have h := rank_mod_four_of_uniform_gap b unit shape gap positive common
  omega

private def endpoint (q x : Int) : Int := if x = q then 1 else 0

private theorem chain_endpoints (a b c d e f : Int) (ab : a < b) (cd : c < d)
    (ef : e < f) (ac : a ≤ c)
    (balance : ∀ q, endpoint q a - endpoint q b + (endpoint q c - endpoint q d) =
      endpoint q e - endpoint q f) :
    a = e ∧ b = c ∧ d = f := by
  have ae : a = e := by
    rcases Int.lt_trichotomy a e with h | rfl | h
    · have hba : b ≠ a := by omega
      have hda : d ≠ a := by omega
      have hea : e ≠ a := by omega
      have hfa : f ≠ a := by omega
      have atA := balance a
      simp [endpoint, hba, hda, hea, hfa] at atA
      split at atA <;> omega
    · rfl
    · have hae : a ≠ e := by omega
      have hbe : b ≠ e := by omega
      have hce : c ≠ e := by omega
      have hde : d ≠ e := by omega
      have hfe : f ≠ e := by omega
      simpa [endpoint, hae, hbe, hce, hde, hfe] using balance e
  subst e
  have tail (q : Int) : endpoint q c + endpoint q f = endpoint q b + endpoint q d := by
    have h := balance q
    omega
  have bc : b = c := by
    rcases Int.lt_trichotomy b c with h | rfl | h
    · have hcb : c ≠ b := by omega
      have hdb : d ≠ b := by omega
      have hf : f = b := by
        apply Classical.byContradiction
        intro hfb
        simpa [endpoint, hcb, hdb, hfb] using tail b
      have hbc : b ≠ c := by omega
      have hdc : d ≠ c := by omega
      simpa [endpoint, hf, hbc, hdc] using tail c
    · rfl
    · have hbc : b ≠ c := by omega
      have hdc : d ≠ c := by omega
      have atC := tail c
      simp [endpoint, hbc, hdc] at atC
      split at atC <;> omega
  subst c
  refine ⟨rfl, rfl, ?_⟩
  have atD := tail d
  apply Classical.byContradiction
  intro hfd
  simp [endpoint, Ne.symm hfd] at atD
  omega

private theorem pick_equal_signs (a b c : QuantumPair)
    (moment : weightedGap a + weightedGap b + weightedGap c = 0) :
    ∃ p q r : QuantumPair, [a,b,c].Perm [p,q,r] ∧
      paritySign p.source.1 = paritySign q.source.1 ∧
      paritySign r.source.1 = -paritySign p.source.1 := by
  have ha := a.quantumRise
  have hb := b.quantumRise
  have hc := c.quantumRise
  have rotate : [a,b,c].Perm [b,c,a] := by
    exact (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))
  have switchLast : [a,b,c].Perm [a,c,b] := List.Perm.cons a (List.Perm.swap c b [])
  rcases sign_cases a.source.1 with sa | sa <;>
    rcases sign_cases b.source.1 with sb | sb <;>
    rcases sign_cases c.source.1 with sc | sc
  all_goals simp only [weightedGap, sa, sb, sc, Int.one_mul, Int.neg_mul] at moment
  · omega
  · exact ⟨a,b,c,.refl _,sa.trans sb.symm, by simp [sa,sc]⟩
  · exact ⟨a,c,b,switchLast,sa.trans sc.symm, by simp [sa,sb]⟩
  · exact ⟨b,c,a,rotate,sb.trans sc.symm, by simp [sa,sb]⟩
  · exact ⟨b,c,a,rotate,sb.trans sc.symm, by simp [sa,sb]⟩
  · exact ⟨a,c,b,switchLast,sa.trans sc.symm, by simp [sa,sb]⟩
  · exact ⟨a,b,c,.refl _,sa.trans sb.symm, by simp [sa,sc]⟩
  · omega

private theorem ordered_pair_chain (p q r : QuantumPair)
    (startOrder : p.source.2 ≤ q.source.2)
    (shortSign : paritySign p.source.1 = paritySign q.source.1)
    (longSign : paritySign r.source.1 = -paritySign p.source.1)
    (balance : ∀ j, p.eulerContribution j + q.eulerContribution j + r.eulerContribution j = 0) :
    p.source.2 = r.source.2 ∧ p.target.2 = q.source.2 ∧ q.target.2 = r.target.2 := by
  have hp := p.quantumRise
  have hq := q.quantumRise
  have hr := r.quantumRise
  apply chain_endpoints _ _ _ _ _ _ (by omega) (by omega) (by omega) startOrder
  intro j
  have h := balance j
  change paritySign p.source.1 * (endpoint j p.source.2 - endpoint j p.target.2) +
    paritySign q.source.1 * (endpoint j q.source.2 - endpoint j q.target.2) +
    paritySign r.source.1 * (endpoint j r.source.2 - endpoint j r.target.2) = 0 at h
  rw [← shortSign, longSign] at h
  rcases sign_cases p.source.1 with sign | sign <;> rw [sign] at h <;> grind

/-- At rank seven and canonical degree zero the three quantum intervals
are the two consecutive intervals of a chain and its full interval.
The short intervals have opposite source parity to the full interval. -/
theorem rank_seven_unit_zero_triangle (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 7)
    (above : canonicalClassAbove b 0) (below : ¬ canonicalClassAbove b 1) :
    ∃ p q r : QuantumPair, (homologyDegrees b).Perm
        ((0,0) :: [p,q,r].flatMap QuantumPair.degrees) ∧
      p.source.2 = r.source.2 ∧ p.target.2 = q.source.2 ∧ q.target.2 = r.target.2 ∧
      paritySign p.source.1 = paritySign q.source.1 ∧
      paritySign r.source.1 = -paritySign p.source.1 := by
  obtain ⟨s,pairs,shape,threshold⟩ := homology_degree_pairing b knot
  have hlo := (threshold 0).mp above
  have hhi : ¬ (1 : Int) ≤ s := fun h => below ((threshold 1).mpr h)
  have eq : s = 0 := by omega
  subst s
  have size := shape.length_eq
  rw [rank,List.length_cons,pair_length] at size
  let length : pairs.length = 3 := by omega
  let a := pairs[0]'(length ▸ by decide)
  let c := pairs[1]'(length ▸ by decide)
  let d := pairs[2]'(length ▸ by decide)
  have triple : pairs = [a,c,d] := List.eq_getElem_of_length_eq_three _ length
  rw [triple] at shape
  have moment := (unit_jones_pairing_first_moment b unit shape).symm
  change ([a,c,d].map weightedGap).sum = 0 at moment
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
    ← Int.add_assoc] at moment
  obtain ⟨p,q,r,order,shortSign,longSign⟩ := pick_equal_signs a c d moment
  have reordered := shape.trans ((order.flatMap_right QuantumPair.degrees).cons (0,0))
  have finish (x y z : QuantumPair)
      (form : (homologyDegrees b).Perm ((0,0) :: [x,y,z].flatMap QuantumPair.degrees))
      (same : paritySign x.source.1 = paritySign y.source.1)
      (opposite : paritySign z.source.1 = -paritySign x.source.1)
      (ordered : x.source.2 ≤ y.source.2) :
      ∃ p q r : QuantumPair, (homologyDegrees b).Perm
          ((0,0) :: [p,q,r].flatMap QuantumPair.degrees) ∧
        p.source.2 = r.source.2 ∧ p.target.2 = q.source.2 ∧ q.target.2 = r.target.2 ∧
        paritySign p.source.1 = paritySign q.source.1 ∧
        paritySign r.source.1 = -paritySign p.source.1 := by
    have balance (j : Int) : x.eulerContribution j + y.eulerContribution j +
        z.eulerContribution j = 0 := by
      have h := unit_jones_pairing_balance b unit form j
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
        ← Int.add_assoc] at h
      simpa [oneCoefficient, eq_comm] using h
    obtain ⟨left,join,right⟩ := ordered_pair_chain x y z ordered same opposite balance
    exact ⟨x,y,z,form,left,join,right,same,opposite⟩
  by_cases sorted : p.source.2 ≤ q.source.2
  · exact finish p q r reordered shortSign longSign sorted
  · have swapped := reordered.trans
      (((List.Perm.swap q p [r]).flatMap_right QuantumPair.degrees).cons (0,0))
    exact finish q p r swapped shortSign.symm (by rw [← shortSign]; exact longSign) (by omega)

/-- A rank-seven unit-Jones knot at canonical level zero has a quantum
increase equal to the sum of its other two increases. -/
theorem rank_seven_unit_zero_additive_gap (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 7)
    (above : canonicalClassAbove b 0) (below : ¬ canonicalClassAbove b 1) :
    ∃ p q r : QuantumPair, (homologyDegrees b).Perm
        ((0,0) :: [p,q,r].flatMap QuantumPair.degrees) ∧
      r.target.2 - r.source.2 = (p.target.2 - p.source.2) + (q.target.2 - q.source.2) := by
  obtain ⟨p,q,r,form,left,join,right,_,_⟩ :=
    rank_seven_unit_zero_triangle b knot unit rank above below
  exact ⟨p,q,r,form,by omega⟩

end Jones.Khovanov.Reduction
