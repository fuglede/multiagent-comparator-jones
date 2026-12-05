import Proofs.BarNatanStabilizationColors
import Proofs.BarNatanConjugation

/-! Basis and quantum degree on the vertical sector of a right stabilization. -/

namespace Jones.Khovanov.StabilizationColors

open ConcreteCube ComponentGraph ChainBasis ResolutionComponents BarNatanColoring
open BarNatanConjugation Linearization Pivot BarNatanLocalAlgebra
open BarNatanBasisChange (coefficient)

variable {n : Nat}

/-- The extension with the final crossing smoothed vertically. -/
def vertical (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool) : State (rightWord w sign) :=
  stabilize w sign ⟨s,extra,false,fun eq => (Bool.false_ne_true eq).elim⟩

@[simp] theorem vertical_old_bit (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool)
    (i : Fin w.length) : (vertical w sign s extra).bits (oldIndex w sign i) = s.bits i :=
  stabilize_old_bit _ _ _ _

@[simp] theorem vertical_last_bit (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool) :
    (vertical w sign s extra).bits (lastIndex w sign) = cupBit sign false := stabilize_last_bit _ _ _

@[simp] theorem vertical_color (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool) :
    (vertical w sign s extra).color = extendColor w s.color extra := stabilize_color _ _ _

theorem rows_stabilize (w : BraidWord n) (sign : Sign) (d : Data w) :
    rows (rightWord w sign) (stabilize w sign d).bits =
      (rows w d.source.bits).map StabilizationSmoothing.widenRow ++
        [(Fin.last n, if d.cup then .capCup else .vertical)] := by
  apply List.ext_getElem (by simp [rows])
  intro j hj hj'
  by_cases old : j < w.length
  · let i : Fin w.length := ⟨j, old⟩
    have left := rows_lookup (rightWord w sign) (stabilize w sign d).bits (oldIndex w sign i)
    rw [rightWord_old, stabilize_old_bit] at left
    have right := rows_lookup w d.source.bits i
    rw [List.getElem_append_left (by simpa [rows] using old), List.getElem_map]
    have h₁ := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans left)
    have hj₀ : j < (rows w d.source.bits).length := by simpa [rows] using old
    have h₂ := Option.some.inj ((List.getElem?_eq_getElem hj₀).symm.trans right)
    rw [h₁, h₂]
    rfl
  · have bound : j < w.length+1 := by simpa [rows] using hj
    have eq : j = w.length := by omega
    subst j
    have left := rows_lookup (rightWord w sign) (stabilize w sign d).bits (lastIndex w sign)
    rw [rightWord_last, stabilize_last_bit] at left
    have h₁ := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans left)
    rw [h₁, List.getElem_append_right (by simp [rows])]
    have route_eq : route sign (cupBit sign d.cup) = if d.cup then .capCup else .vertical := by
      cases sign <;> cases d.cup <;> rfl
    simp [route_eq, rows, orientedRows]

theorem stabilize_height (w : BraidWord n) (sign : Sign) (d : Data w) :
    (stabilize w sign d).height = d.source.height + (if cupBit sign d.cup then 1 else 0) := by
  have listEq : List.ofFn (stabilize w sign d).bits = List.ofFn d.source.bits ++ [cupBit sign d.cup] := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [List.getElem_ofFn]
    by_cases old : j < w.length
    · rw [List.getElem_append_left (by simpa using old), List.getElem_ofFn]
      exact stabilize_old_bit w sign d ⟨j,old⟩
    · have h : j < w.length + 1 := by simpa using hj
      have eq : j = w.length := by omega
      subst j
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      exact stabilize_last_bit w sign d
  change (List.ofFn (stabilize w sign d).bits).countP id = (List.ofFn d.source.bits).countP id + _
  simp [listEq]

theorem negativeCrossings_rightWord (w : BraidWord n) (sign : Sign) :
    negativeCrossings (rightWord w sign) = negativeCrossings w + (if sign = .negative then 1 else 0) := by
  cases sign <;> simp [rightWord, negativeCrossings, List.filter_append, List.filter_map, Function.comp_def, Crossing.widen]

theorem writhe_rightWord (w : BraidWord n) (sign : Sign) : writhe (rightWord w sign) = writhe w + sign.exponent := by
  simp [rightWord, writhe, List.map_append, List.sum_append, List.map_map, Function.comp_def, Crossing.widen]

theorem stabilize_homological (w : BraidWord n) (sign : Sign) (d : Data w) :
    (stabilize w sign d).bidegree.1 = d.source.bidegree.1 +
      (if d.cup then sign.exponent else 0) := by
  change homologicalDegree (rightWord w sign) (stabilize w sign d).height = homologicalDegree w d.source.height + _
  rw [homologicalDegree, homologicalDegree, stabilize_height, negativeCrossings_rightWord]
  cases sign <;> cases d.cup <;> simp [cupBit, Sign.exponent] <;> omega

/-- The vertical state adds the writhe of the new crossing and the
weight of its free circle. -/
theorem vertical_quantum (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool) :
    (vertical w sign s extra).bidegree.2 = s.bidegree.2 + sign.exponent +
      Khovanov.ResolutionLabelDegree.labelWeight extra := by
  let rs := rows w s.bits
  let t := vertical w sign s extra
  have color := StabilizationSmoothing.totalWeight_stabilize_vertical rs s.color t.color extra s.colored
  have agree : ∀ x ∈ closedVertices (n+1) (rs.length+1), t.color x =
      if x.2 = n+1 then extra else if x.1 = rs.length+1 then s.color (0,x.2) else s.color x := by
    intro x hx
    have grid : x ∈ closedVertices (n+1) (w.length+1) := by simpa [rs, rows] using hx
    change (vertical w sign s extra).color x = _
    rw [vertical_color]
    have len : rs.length = w.length := by simp [rs, rows]
    obtain ⟨r,_⟩ := mem_closedVertices.mp grid
    simp only [extendColor, grid, ite_true, len]
    by_cases col : x.2 = n+1
    · simp [col]
    · by_cases bot : x.1 = w.length+1
      · simp [col, bot, show ¬ w.length+1 ≤ w.length by omega]
      · simp [col, bot, show x.1 ≤ w.length by omega]
  have weight := color agree
  change quantumShift (rightWord w sign) t.height + labelDegree t.labels =
    quantumShift w s.height + labelDegree s.labels + sign.exponent + _
  have ht := labelDegree_of_circleWeight t
  have hs := labelDegree_of_circleWeight s
  change labelDegree t.labels = Khovanov.ResolutionLabelDegree.totalWeight
    (closedComponents (rows (rightWord w sign) t.bits)) t.color + 1 at ht
  change labelDegree s.labels = Khovanov.ResolutionLabelDegree.totalWeight (closedComponents rs) s.color + 1 at hs
  have extendedRows : rows (rightWord w sign) t.bits =
      rs.map StabilizationSmoothing.widenRow ++ [(Fin.last n, .vertical)] := rows_stabilize w sign _
  rw [ht, hs, extendedRows, weight]
  have hom : homologicalDegree (rightWord w sign) t.height = homologicalDegree w s.height := by
    exact (stabilize_homological w sign _).trans (Int.add_zero _)
  simp only [quantumShift, hom, writhe_rightWord]
  omega

/-- In a positive stabilization the free label X has shift zero and
the free label 1 has shift two. -/
theorem vertical_quantum_positive (w : BraidWord n) (s : State w) (extra : Bool) :
    (vertical w .positive s extra).bidegree.2 = s.bidegree.2 + (if extra then 0 else 2) := by
  rw [vertical_quantum]
  cases extra <;> simp [Khovanov.ResolutionLabelDegree.labelWeight, Sign.exponent] <;> omega

theorem vertical_bits {w : BraidWord n} (sign : Sign) {s t : State w} (bits : s.bits = t.bits)
    (a b : Bool) : (vertical w sign s a).bits = (vertical w sign t b).bits := by
  funext j
  rcases newIndex_cases w sign j with rfl | ⟨i,rfl⟩
  · simp
  · simp only [vertical_old_bit, bits]

/-- The basis-change coefficient on the vertical sector factors into
its old coefficient and the extra circle's coefficient. -/
theorem coefficient_vertical {w : BraidWord n} (sign : Sign) {s t : State w} (bits : s.bits = t.bits)
    (a b : Bool) : coefficient (vertical w sign s a).labels (vertical w sign t b).labels =
      (coefficient s.labels t.labels && changeBasis a b) := by
  let rs := rows w t.bits
  let r := rows (rightWord w sign) (vertical w sign t b).bits
  have hs : s.labels ∈ labelings (closedComponents rs) := by
    change s.labels ∈ labelings (closedComponents (rows w t.bits))
    rw [← bits]
    exact s.valid
  have hvs : (vertical w sign s a).labels ∈ labelings (closedComponents r) := by
    change (vertical w sign s a).labels ∈ labelings (closedComponents (rows _ (vertical w sign t b).bits))
    rw [← vertical_bits sign bits a b]
    exact (vertical w sign s a).valid
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, BarNatanEdgeTensor.coefficient_eq_true_iff rs hs t.valid,
    BarNatanEdgeTensor.coefficient_eq_true_iff r hvs (vertical w sign t b).valid]
  change (∀ x, changeBasis ((vertical w sign s a).color x) ((vertical w sign t b).color x) = true) ↔
    (∀ x, changeBasis (s.color x) (t.color x) = true) ∧ changeBasis a b = true
  simp only [vertical_color]
  constructor
  · intro test
    refine ⟨fun x => ?_, ?_⟩
    · by_cases hx : x ∈ closedVertices n w.length
      · simpa only [extendColor_old w _ _ hx] using test x
      · rw [s.padding x hx, t.padding x hx]
        rfl
    · simpa only [extendColor_extra w _ _ (Nat.zero_le _)] using test (0,n+1)
  · rintro ⟨old,extra⟩ x
    by_cases grid : x ∈ closedVertices (n+1) (w.length+1)
    · obtain ⟨row,col⟩ := mem_closedVertices.mp grid
      by_cases lastCol : x.2 = n+1
      · have eq : x = (x.1,n+1) := Prod.ext rfl lastCol
        rw [eq, extendColor_extra w _ _ row, extendColor_extra w _ _ row]
        exact extra
      · by_cases lastRow : x.1 = w.length+1
        · have eq : x = (w.length+1,x.2) := Prod.ext lastRow rfl
          have colOld : x.2 ≤ n := by omega
          rw [eq, extendColor_bottom w _ _ colOld, extendColor_bottom w _ _ colOld]
          exact old _
        · have oldGrid : x ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨by omega,by omega⟩
          simpa only [extendColor_old w _ _ oldGrid] using old x
    · simp [extendColor, grid, changeBasis]

private theorem vertical_family_nodup (w : BraidWord n) (sign : Sign) (bits : Fin w.length → Bool) :
    ((fiber w bits).flatMap (fun s => [vertical w sign s false, vertical w sign s true])).Nodup := by
  rw [List.Nodup, List.pairwise_flatMap]
  constructor
  · intro s _
    have ne : vertical w sign s false ≠ vertical w sign s true := by
      intro eq
      have col := congrArg (fun t : State (rightWord w sign) => (recover w sign t).extra) eq
      change (recover w sign (stabilize w sign _)).extra = (recover w sign (stabilize w sign _)).extra at col
      rw [recover_stabilize, recover_stabilize] at col
      contradiction
    simp [ne]
  · refine (fiber_nodup bits).imp ?_
    intro s t ne x hx y hy eq
    have source (s : State w) (x : State (rightWord w sign))
        (h : x ∈ [vertical w sign s false, vertical w sign s true]) : (recover w sign x).source = s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [vertical]
    exact ne ((source s x hx).symm.trans ((congrArg (fun z : State (rightWord w sign) =>
      (recover w sign z).source) eq).trans (source t y hy)))

private theorem vertical_family (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool) :
    (fiber (rightWord w sign) (vertical w sign s extra).bits).Perm
      ((fiber w s.bits).flatMap (fun t => [vertical w sign t false,vertical w sign t true])) := by
  apply (List.perm_ext_iff_of_nodup (fiber_nodup _) (vertical_family_nodup w sign _)).mpr
  intro t
  rw [mem_fiber, List.mem_flatMap]
  constructor
  · intro bits
    let d := recover w sign t
    have bs : d.source.bits = s.bits := by
      funext i
      rw [recover_bits, bits, vertical_old_bit]
    have cup : d.cup = false := by rw [recover_cup, bits, vertical_last_bit, cupBit_twice]
    have ht : t = vertical w sign d.source d.extra := by
      rw [← stabilize_recover w sign t]
      have eq := data_ext d ⟨d.source,d.extra,false,fun e => (Bool.false_ne_true e).elim⟩ rfl rfl cup
      exact congrArg (stabilize w sign) eq
    refine ⟨d.source,mem_fiber.mpr bs,?_⟩
    cases he : d.extra <;> simp [ht, he]
  · rintro ⟨u,hu,ht⟩
    have bits := mem_fiber.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact vertical_bits sign bits _ _

/-- A sum at a vertical resolution splits into the old labels and the two
labels of the extra circle. -/
theorem sum_vertical_fiber (w : BraidWord n) (sign : Sign) (s : State w) (extra : Bool)
    (f : State (rightWord w sign) → Bool) :
    sum (fiber (rightWord w sign) (vertical w sign s extra).bits) f =
      sum (fiber w s.bits) (fun t => f (vertical w sign t false) ^^ f (vertical w sign t true)) := by
  rw [sum_perm (vertical_family w sign s extra), sum_flatMap]
  simp

end Jones.Khovanov.StabilizationColors
