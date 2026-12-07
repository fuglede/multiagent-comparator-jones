import Proofs.KhovanovRankFiveRationalCutProfile

/-! The mod-two upper cut in the positive exceptional table has one
homology generator in degree zero and one in degree one. -/

namespace Jones.Khovanov.Reduction

open Pivot
open BarNatanConjugation (monomialComplex)
open ConcreteCube (State)

private theorem positive_pair_order :
    ∀ x ∈ positiveAmbiguousWidthFourTable, ∀ y ∈ positiveAmbiguousWidthFourTable,
    ∀ z ∈ positiveAmbiguousWidthFourTable, ∀ t ∈ positiveAmbiguousWidthFourTable,
    [(0,2),x,y,z,t].Perm positiveAmbiguousWidthFourTable →
    y.1 = x.1 + 1 → t.1 = z.1 + 1 → 4 ≤ y.2 - x.2 → y.2 - x.2 ≤ t.2 - z.2 →
    x = (1,2) ∧ y = (2,6) ∧ z = (0,0) ∧ t = (1,6) := by decide +kernel

/-- Two homogeneous cycle representatives form a basis for the mod-two
homology of the upper subcomplex at quantum degree two. -/
structure PositiveBinaryUpperBasis (b : Braid) where
  degreeZero : (monomialComplex b.word).Cycle
  degreeOne : (monomialComplex b.word).Cycle
  zeroAbove : Above (fun s : State b.word => s.bidegree.2) 2 degreeZero.val
  oneAbove : Above (fun s : State b.word => s.bidegree.2) 2 degreeOne.val
  zeroGraded : supportedIn (fun s : State b.word => s.bidegree.1) 0 degreeZero.val
  oneGraded : supportedIn (fun s : State b.word => s.bidegree.1) 1 degreeOne.val
  zeroNonboundary : ¬ BoundsAbove (monomialComplex b.word) (fun s => s.bidegree.2) 2 degreeZero.val
  oneNonboundary : ¬ BoundsAbove (monomialComplex b.word) (fun s => s.bidegree.2) 2 degreeOne.val
  spans : ∀ {p z}, Above (fun s : State b.word => s.bidegree.2) 2 z →
    supportedIn (fun s : State b.word => s.bidegree.1) p z → (monomialComplex b.word).d z = zero →
    ∃ a b', (p ≠ 0 → a = false) ∧ (p ≠ 1 → b' = false) ∧
      BoundsAbove (monomialComplex b.word) (fun s => s.bidegree.2) 2
        (add z (add (scale a degreeZero.val) (scale b' degreeOne.val)))

theorem positive_binary_upper_basis (b : Braid) (knot : IsKnot b)
    (table : (homologyDegrees b).Perm positiveAmbiguousWidthFourTable)
    (ten : (RationalBarNatan.unreducedComplex b.word).HasRank 10)
    (level : ∀ p, canonicalClassAbove b p ↔ p ≤ 2) : Nonempty (PositiveBinaryUpperBasis b) := by
  let c := (braidNormalForm b).terminal
  let model := braidFilteredModel b
  let D := monomialComplex b.word
  let origQ (t : State b.word) := t.bidegree.2
  let origH (t : State b.word) := t.bidegree.1
  let q (t : c.Index) := (c.degree t).2
  let h (t : c.Index) := (c.degree t).1
  have length : (homologyDegrees b).length = 5 := table.length_eq.trans (by decide)
  have size : c.nodes.length = 5 := by simpa [homologyDegrees,FiniteComplex.degreeTable,c] using length
  have firstZero := RationalBarNatan.firstDifferential_eq_zero_of_unreduced_max b (by rwa [length])
  obtain ⟨e,f,r,first,second,ordered,threshold⟩ :=
    rank_five_selected_pivots c.nodes c.nodup c.complete size c.degree (transferredOneCoordinate b knot)
      model.homologicalShift model.raises (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  have attained (j : Int) : canonicalClassAbove b j ↔ j ≤ r := model.classAbove_iff.trans (threshold j)
  have rEq : r = 2 := Int.le_antisymm ((level r).mp ((attained r).mpr (Int.le_refl _)))
    ((attained 2).mp ((level 2).mpr (Int.le_refl _)))
  rw [rEq] at ordered
  have positive := ordered.symm.trans table
  have inTable (u : Int × Int) (mem : u ∈ [(0,2),c.degree e.source,c.degree e.target,
      c.degree f.source.val,c.degree f.target.val]) : u ∈ positiveAmbiguousWidthFourTable := positive.mem_iff.mp mem
  have firstAdj := degree_nonzero model.homologicalShift e.nonzero
  have nextAdj : RaisesDegree (fun t : e.Surviving => h t.val) e.reduced :=
    e.reduced_raises_degree firstAdj model.homologicalShift
  have secondAdj := degree_nonzero nextAdj f.nonzero
  have firstTwo := gap_nonzero model.raises e.nonzero
  have firstEven := homology_degree_quantum_even b knot (g := c.degree e.source) (ordered.mem_iff.mpr (by simp))
  have targetEven := homology_degree_quantum_even b knot (g := c.degree e.target) (ordered.mem_iff.mpr (by simp))
  have notTwo : q e.target - q e.source ≠ 2 := by
    intro gap
    exact (firstDifferential_nonzero_of_transferred_gap_two b e.nonzero gap) (firstZero _)
  have firstFour : 4 ≤ q e.target - q e.source := by
    change 2 ≤ q e.target - q e.source at firstTwo
    change q e.source % 2 = 0 at firstEven
    change q e.target % 2 = 0 at targetEven
    omega
  have least₁ : RaisesFiltration q (q e.target - q e.source) model.transferred :=
    differential_raises_from_columns c.nodes c.nodup c.complete
      (fun _ _ => minimumEntry_bound c.complete first _ model.homologicalShift)
  have rises₂ : RaisesFiltration (fun t : e.Surviving => q t.val) (q e.target - q e.source) e.reduced :=
    selected_reduced_raises c.nodup c.complete model.homologicalShift first
  have compare := gap_nonzero rises₂ f.nonzero
  obtain ⟨eSource,eTarget,fSource,fTarget⟩ := positive_pair_order
    _ (inTable _ (by simp)) _ (inTable _ (by simp)) _ (inTable _ (by simp)) _ (inTable _ (by simp))
    positive firstAdj secondAdj firstFour compare
  let ns := e.remaining c.nodes
  let grade (t : e.Surviving) := c.degree t.val
  let q₁ (t : e.Surviving) := (grade t).2
  let h₁ (t : e.Surviving) := (grade t).1
  have complete (t : e.Surviving) : t ∈ ns := (e.mem_remaining c.nodes t).mpr (c.complete t.val)
  have nodup : ns.Nodup := e.remaining_nodup c.nodes c.nodup
  have rest : (ns.map grade).Perm [(0,2),(0,0),(1,6)] := by
    have mapped := (e.remaining_perm c.nodes c.nodup (c.complete e.source) (c.complete e.target)).map c.degree
    have adjusted : (c.degree e.source :: c.degree e.target :: ns.map grade).Perm
        [(0,2),c.degree e.source,c.degree e.target,c.degree f.source.val,c.degree f.target.val] := by
      exact (by simpa only [List.map_cons,List.map_map,Function.comp_def] using mapped.symm :
        (c.degree e.source :: c.degree e.target :: ns.map grade).Perm (c.nodes.map c.degree)).trans ordered
    have shuffle : [(0,2),c.degree e.source,c.degree e.target,c.degree f.source.val,c.degree f.target.val].Perm
        [c.degree e.source,c.degree e.target,(0,2),c.degree f.source.val,c.degree f.target.val] :=
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    have erases := List.Perm.cons_inv (List.Perm.cons_inv (adjusted.trans shuffle))
    rwa [fSource,fTarget] at erases
  have injective := injective_of_nodup_complete_map ns grade complete
    (rest.nodup_iff.mpr (by decide))
  obtain ⟨t₀,_,g₀⟩ := List.mem_map.mp (rest.mem_iff.mpr (by simp : (0,2) ∈ ([(0,2),(0,0),(1,6)] : List (Int × Int))))
  let t₁ := f.target
  have g₁ : grade t₁ = (1,6) := fTarget
  have degrees (t : e.Surviving) : grade t = (0,2) ∨ grade t = (0,0) ∨ grade t = (1,6) := by
    have mem := rest.mem_iff.mp (List.mem_map_of_mem (complete t))
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have least₂ : RaisesFiltration q₁ 6 e.reduced := by
    have gapEq : q₁ f.target - q₁ f.source = 6 := by
      change (c.degree f.target.val).2 - (c.degree f.source.val).2 = 6
      rw [fTarget,fSource]
      decide
    rw [← gapEq]
    intro _ _ above
    exact differential_raises_from_columns ns nodup complete
      (fun _ _ => minimumEntry_bound complete second _ nextAdj) above
  have highZero {v : Vector e.Surviving} (high : Above q₁ 2 v) : e.reduced.d v = zero := by
    funext t
    have below : q₁ t < 2 + 6 := by
      rcases degrees t with eq | eq | eq <;> simp [q₁,eq]
    exact least₂ high t below
  have sameSide : q e.source < 2 → q e.target < 2 := by
    intro below
    change (c.degree e.source).2 < 2 at below
    rw [eSource] at below
    omega
  have undo (j : Int) : (j - 1) + 1 = j := by omega
  have undo' (j : Int) : (j + 1) - 1 = j := by omega
  have back : h e.source = h e.target - 1 := by
    change h e.target = h e.source + 1 at firstAdj
    omega
  have liftReduced (t : e.Surviving) (gHigh : 2 ≤ q₁ t) :
      ∃ z : D.Cycle, Above origQ 2 z.val ∧ supportedIn origH (h₁ t) z.val ∧
        e.retract (model.lowerVector z.val) = basis t := by
    have above : Above q₁ 2 (basis t) := fun s off =>
      basis_above q₁ t s (Int.lt_of_lt_of_le off gHigh)
    have inclHigh := e.inclusion_above (Int.le_refl _) least₁ above
    have support : supportedIn h₁ (h₁ t) (basis t) := by
      intro s off
      have different : s ≠ t := fun eq => off (congrArg h₁ eq)
      exact decide_eq_false (fun eq : t = s => different eq.symm)
    have inclDegree := e.inclusion_supported h (· + 1) (· - 1) undo undo' back model.homologicalShift support
    have inclClosed : model.transferred.d (e.inclusion (basis t)) = zero := by
      rw [← e.include_chain, highZero above, e.inclusion_zero]
    obtain ⟨v,vHigh,vDegree,vClosed,read⟩ := model.lift_upper_cycle inclHigh inclDegree inclClosed
    exact ⟨⟨v,vClosed⟩,vHigh,vDegree,(congrArg e.retract read).trans (e.retract_include _)⟩
  have q₀ : q₁ t₀ = 2 := congrArg Prod.snd g₀
  have qt₁ : q₁ t₁ = 6 := congrArg Prod.snd g₁
  obtain ⟨z₀,above₀,gr₀,read₀⟩ := liftReduced t₀ (by rw [q₀]; decide)
  obtain ⟨z₁,above₁,gr₁,read₁⟩ := liftReduced t₁ (by rw [qt₁]; decide)
  have h₀ : h₁ t₀ = 0 := congrArg Prod.fst g₀
  have ht₁ : h₁ t₁ = 1 := congrArg Prod.fst g₁
  let read (v : Vector (State b.word)) := e.retract (model.lowerVector v)
  have readAdd (v w : Vector (State b.word)) : read (add v w) = add (read v) (read w) := by
    exact (congrArg e.retract (model.lower_add v w)).trans (e.retract_add _ _)
  have readScale (a : Bool) (v : Vector (State b.word)) : read (scale a v) = scale a (read v) := by
    cases a with
    | false => exact (congrArg e.retract model.lower_zero).trans e.retract_zero
    | true => rfl
  have readHigh {v : Vector (State b.word)} (above : Above origQ 2 v) : Above q₁ 2 (read v) :=
    e.retract_above (Int.le_refl _) least₁ (model.lower_above above)
  have boundsIff {v : Vector (State b.word)} (above : Above origQ 2 v) (closed : D.d v = zero) :
      BoundsAbove D origQ 2 v ↔ read v = zero := by
    constructor
    · rintro ⟨w,high,boundary⟩
      exact (congrArg read boundary).symm.trans
        ((congrArg e.retract (model.lower_chain w)).trans
          ((e.retract_chain _).trans (highZero (readHigh high))))
    · intro vanishes
      apply model.bounds_above_of_lower above closed
      apply e.boundsAbove_of_retract (Int.le_refl _) least₁ sameSide (model.lower_above above)
      · exact (model.lower_chain v).symm.trans ((congrArg model.lowerVector closed).trans model.lower_zero)
      · exact ⟨zero,fun _ _ => rfl,e.reduced.map_zero.trans vanishes.symm⟩
  refine ⟨⟨z₀,z₁,above₀,above₁,h₀ ▸ gr₀,ht₁ ▸ gr₁,?_,?_,?_⟩⟩
  · intro bounds
    have eq := (boundsIff above₀ z₀.property).mp bounds
    exact Bool.false_ne_true (by simpa [read₀,basis,zero,read] using congrFun eq.symm t₀)
  · intro bounds
    have eq := (boundsIff above₁ z₁.property).mp bounds
    exact Bool.false_ne_true (by simpa [read₁,basis,zero,read] using congrFun eq.symm t₁)
  · intro p v above support closed
    have reducedSupport : supportedIn h₁ p (read v) :=
      e.retract_supported h (· + 1) (· - 1) undo undo' back model.homologicalShift (model.lower_degree support)
    let a := read v t₀
    let a' := read v t₁
    have readBasis : read v = add (scale a (basis t₀)) (scale a' (basis t₁)) := by
      funext t
      rcases degrees t with eq | eq | eq
      · have same := injective (eq.trans g₀.symm)
        subst t
        have ne : t₁ ≠ t₀ := fun same => by
          have diff := congrArg q₁ same
          omega
        simp [a,add,scale,basis,ne]
      · have below : q₁ t < 2 := by change (grade t).2 < 2; rw [eq]; decide
        have ne₀ : t₀ ≠ t := fun same => by have diff := congrArg q₁ same; omega
        have ne₁ : t₁ ≠ t := fun same => by have diff := congrArg q₁ same; omega
        rw [readHigh above t below]
        simp [add,scale,basis,ne₀,ne₁]
      · have same := injective (eq.trans g₁.symm)
        subst t
        have ne : t₀ ≠ t₁ := fun same => by
          have diff := congrArg q₁ same
          omega
        simp [a',add,scale,basis,ne]
    have z₀High : Above origQ 2 (scale a z₀.val) := by
      cases a with
      | false => exact above_zero _ _
      | true => exact above₀
    have z₁High : Above origQ 2 (scale a' z₁.val) := by
      cases a' with
      | false => exact above_zero _ _
      | true => exact above₁
    refine ⟨a,a',fun off => reducedSupport t₀ (fun eq => off (eq.symm.trans h₀)),
      fun off => reducedSupport t₁ (fun eq => off (eq.symm.trans ht₁)),?_⟩
    apply (boundsIff (above.add (z₀High.add z₁High)) ?_).mpr
    · rw [readAdd,readAdd,readScale,readScale,show read z₀.val = basis t₀ from read₀,
        show read z₁.val = basis t₁ from read₁]
      conv => lhs; lhs; rw [readBasis]
      exact add_self _
    · change D.d (add v (add (scale a z₀.val) (scale a' z₁.val))) = zero
      rw [D.map_add,D.map_add,D.map_scale,D.map_scale,closed,z₀.property,z₁.property]
      cases a <;> cases a' <;> simp

end Jones.Khovanov.Reduction
