import Proofs.FourStrandMinimalOrder
import Proofs.BraidReversal
import Proofs.SingletonWidthReduction
import Proofs.JonesMarkovInvariance

/-! Reflection across the center strand identifies four-strand orders. -/

namespace Jones.FourStrandMinimalOrder

open FourStrandNine (Indices Word)
open FourStrandBlockOrder BraidOrderSymmetry HorizontalReflection ResolutionComponents

private theorem knot_reflect {w : Word} (h : IsKnot ⟨3,w⟩) :
    IsKnot (reflectWord ⟨3,w⟩) := by
  change componentCount ((w.map reflectCrossing).map fun c => (c.index, Routing.crossed)) = 1
  change componentCount (w.map fun c => (c.index, Routing.crossed)) = 1 at h
  have reflected := componentCount_reflect (w.map fun c => (c.index, Routing.crossed))
  simpa only [List.map_map, Function.comp_def, reflectRow, reflectCrossing, h] using reflected

/-- A reflected rotation needs to be block ordered before comparing codes. -/
def reflectionMinimal (order : Indices) : Bool :=
  let reflected : Word := order.map fun i => ⟨i.rev,.positive⟩
  (List.range order.length).all fun cut =>
    let r := rotate reflected cut
    (r.map Crossing.index).head? != some 1 ||
      code order ≤ code ((normalize r).map Crossing.index)

private theorem reflection_bound {w v : Word}
    (move : MarkovEquivalent (reflectWord ⟨3,w⟩) ⟨3,v⟩)
    (size : v.length = w.length) (least : IsMinimal v)
    (less : code (w.map Crossing.index) ≤ code (v.map Crossing.index)) :
    reflectionMinimal (w.map Crossing.index) = true := by
  apply List.all_eq_true.mpr
  intro cut _
  let u := w.map reflectCrossing
  let r := rotate u cut
  let rPos := rotate ((w.map Crossing.index).map fun i => (⟨i.rev,.positive⟩ : Crossing 3)) cut
  have same : rPos.map Crossing.index = r.map Crossing.index := by
    simp [rPos, r, u, rotate, List.map_append, List.map_drop, List.map_take, List.map_map,
      Function.comp_def, reflectCrossing]
  change ((rPos.map Crossing.index).head? != some 1 ||
    decide (code (w.map Crossing.index) ≤ code ((normalize rPos).map Crossing.index))) = true
  by_cases atMiddle : (r.map Crossing.index).head? = some 1
  · have normal : Normal (normalize r) := by
      refine ⟨normalize_ordered _,?_⟩
      cases split : r with
      | nil => simp [split] at atMiddle
      | cons c tail =>
        have head : c.index = 1 := by simpa [split] using atMiddle
        simp [normalize_middle_head _ _ head, head]
    have length : (normalize r).length = v.length := by
      rw [(normalize_perm r).length_eq, size]
      simp only [r, u, rotate, List.length_append, List.length_drop, List.length_take, List.length_map]
      omega
    have reached : MarkovEquivalent ⟨3,v⟩ ⟨3,normalize r⟩ :=
      move.symm.trans ((rotate_markov u cut).trans (normalize_equiv r).markov)
    have bound := Nat.le_trans less (least _ reached length normal)
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (by rwa [normalize_indices_congr same])))
  · exact Bool.or_eq_true_iff.mpr (.inl (by simpa only [same, bne_iff_ne] using atMiddle))

/-- Keep the least order among both horizontal orientations. -/
theorem normal_representative_reflect (w : Word) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    ∃ v : Word, (IsUnknot ⟨3,w⟩ ↔ IsUnknot ⟨3,v⟩) ∧ v.length = w.length ∧
      Normal v ∧ IsMinimal v ∧ reflectionMinimal (v.map Crossing.index) = true ∧
      IsKnot ⟨3,v⟩ ∧ jonesCoefficient ⟨3,v⟩ = oneCoefficient := by
  obtain ⟨v,a,va,normalV,leastV⟩ := normal_representative w knot
  let reflected : Word := w.map reflectCrossing
  have reflectKnot : IsKnot ⟨3,reflected⟩ := knot_reflect knot
  have reflectUnit : jonesCoefficient ⟨3,reflected⟩ = oneCoefficient :=
    (jonesCoefficient_reflect w).trans unit
  obtain ⟨q,b,qb,normalQ,leastQ⟩ := normal_representative reflected reflectKnot
  have qb' : q.length = w.length := qb.trans (List.length_map _)
  have equivV : IsUnknot ⟨3,w⟩ ↔ IsUnknot ⟨3,v⟩ := ⟨a.symm.trans,a.trans⟩
  have equivQ : IsUnknot ⟨3,w⟩ ↔ IsUnknot ⟨3,q⟩ :=
    (isUnknot_reflectWord_iff _).symm.trans ⟨b.symm.trans,b.trans⟩
  by_cases lower : code (v.map Crossing.index) ≤ code (q.map Crossing.index)
  · have path : MarkovEquivalent (reflectWord ⟨3,v⟩) ⟨3,q⟩ :=
      (markov_reflectWord a).symm.trans b
    exact ⟨v,equivV,va,normalV,leastV,reflection_bound path (qb'.trans va.symm) leastQ lower,
      SingletonCut.isKnot_of_markov a knot,(jonesCoefficient_markov a).symm.trans unit⟩
  · have reverse : MarkovEquivalent ⟨3,w⟩ (reflectWord ⟨3,q⟩) := by
      simpa only [show (⟨3,reflected⟩ : Braid) = reflectWord ⟨3,w⟩ from rfl, reflectWord_twice]
        using markov_reflectWord b
    exact ⟨q,equivQ,qb',normalQ,leastQ,
      reflection_bound (reverse.symm.trans a) (va.trans qb'.symm) leastV (by omega),
      SingletonCut.isKnot_of_markov b reflectKnot,(jonesCoefficient_markov b).symm.trans reflectUnit⟩

end Jones.FourStrandMinimalOrder
