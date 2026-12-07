import Proofs.KhovanovBinaryAcyclicityRank
import Proofs.KhovanovRationalCanonicalBounds
import Proofs.KhovanovFilteredAcyclicity

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open Pivot (Above AcyclicAbove AcyclicBelow)
open BarNatanConjugation (monomialComplex)
open UnreducedCube (parity)

local instance : OfNat Bool 0 where
  ofNat := false

theorem specialized_preserves_quantum (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (v : State b.word → Rat) (high : ∀ t, t.bidegree.2 < cutoff → v t = 0) :
    ∀ t, t.bidegree.2 < cutoff → specializedDifferential b.word v t = 0 := by
  have twice (t : State b.word) : 2 * sliceWeight t = t.bidegree.2 := by
    have even := Reduction.state_quantum_even b knot t
    change 2 * (t.bidegree.2 / 2) = t.bidegree.2
    omega
  have input : RationalFiltration.Filtered sliceWeight ((cutoff + 1) / 2) v := by
    intro t ht
    apply high t
    have := twice t
    omega
  intro t below
  apply specializedDifferential_preserves _ v input t
  have := twice t
  omega

theorem integral_preserves_quantum (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (v : State b.word → Int) (high : ∀ t, t.bidegree.2 < cutoff → v t = 0) :
    ∀ t, t.bidegree.2 < cutoff → integralSpecialization v t = 0 := by
  have lifted (t : State b.word) (ht : t.bidegree.2 < cutoff) : rationalize v t = 0 := by
    change (v t : Rat) = 0
    rw [high t ht, Rat.intCast_zero]
  intro t ht
  apply Rat.intCast_inj.mp
  exact (congrFun (rationalize_integralSpecialization v) t).trans
    (specialized_preserves_quantum b knot cutoff (rationalize v) lifted t ht)

private def kept (b : Braid) (q : Int) (upper : Bool) (t : State b.word) : Prop :=
  decide (q ≤ t.bidegree.2) = upper

private instance (b : Braid) (q : Int) (upper : Bool) : DecidablePred (kept b q upper) :=
  fun _ => inferInstanceAs (Decidable (_ = upper))

private theorem kept_upper {b : Braid} {q : Int} {t : State b.word} : kept b q true t ↔ q ≤ t.bidegree.2 := by
  simp [kept]

private theorem kept_lower {b : Braid} {q : Int} {t : State b.word} : kept b q false t ↔ t.bidegree.2 < q := by
  simp [kept, Int.not_le]

private abbrev CutState (b : Braid) (q : Int) (upper : Bool) := {t : State b.word // kept b q upper t}

private def embedCut {R : Type} [OfNat R 0] {b : Braid} {q : Int} {upper : Bool}
    (v : CutState b q upper → R) (t : State b.word) : R := if h : kept b q upper t then v ⟨t,h⟩ else 0

private def cutDifferential {R : Type} [OfNat R 0] {b : Braid} {q : Int} {upper : Bool}
    (d : (State b.word → R) → State b.word → R) (v : CutState b q upper → R) (t : CutState b q upper) : R :=
  d (embedCut v) t.val

private def chooseCut (b : Braid) (q : Int) (upper : Bool) (t : State b.word) : Option (CutState b q upper) :=
  if h : kept b q upper t then some ⟨t,h⟩ else none

private def cutStates (b : Braid) (q : Int) (upper : Bool) : List (CutState b q upper) :=
  (ConcreteCube.states b.word).filterMap (chooseCut b q upper)

private theorem cutStates_complete {b : Braid} {q : Int} {upper : Bool} (t : CutState b q upper) :
    t ∈ cutStates b q upper :=
  List.mem_filterMap.mpr ⟨t.val, ConcreteCube.mem_states t.val, dite_eq_left t.property⟩

private theorem cutStates_nodup (b : Braid) (q : Int) (upper : Bool) : (cutStates b q upper).Nodup := by
  have project (ls : List (State b.word)) :
      (ls.filterMap (chooseCut b q upper)).map Subtype.val = ls.filter (fun t => decide (kept b q upper t)) := by
    induction ls with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.filterMap_cons, List.filter_cons, chooseCut]
      by_cases h : kept b q upper t
      · simp only [dite_eq_left h, decide_eq_true_eq, ite_eq_left h, List.map_cons, ih]
      · simp only [dite_eq_right h, decide_eq_true_eq, ite_eq_right h, ih]
  have nd : ((cutStates b q upper).map Subtype.val).Nodup := by
    rw [cutStates, project]
    exact (ConcreteCube.states_nodup _).filter _
  exact (List.pairwise_map.mp nd).imp fun different eq => different (congrArg Subtype.val eq)

private theorem integral_cut_square (b : Braid) (knot : IsKnot b) (q : Int) (upper : Bool)
    (v : CutState b q upper → Int) :
    cutDifferential integralSpecialization (cutDifferential integralSpecialization v) = fun _ => 0 := by
  let w := integralSpecialization (embedCut v)
  let cut := embedCut (fun t : CutState b q upper => w t.val)
  change (fun t : CutState b q upper => integralSpecialization cut t.val) = _
  have closed : integralSpecialization w = fun _ => 0 := integralSpecialization_square _
  cases upper with
  | true =>
    have high (t : State b.word) (ht : t.bidegree.2 < q) : embedCut v t = 0 :=
      dite_eq_right (fun h => (Int.not_lt_of_ge (kept_upper.mp h) ht))
    have same : cut = w := by
      funext t
      by_cases h : kept b q true t
      · exact dite_eq_left h
      · unfold cut embedCut
        rw [dite_eq_right h]
        exact (integral_preserves_quantum b knot q _ high t (Int.lt_of_not_ge (fun ht => h (kept_upper.mpr ht)))).symm
    rw [same, closed]
  | false =>
    let defect (t : State b.word) := cut t + (-1 : Int) * w t
    have high (t : State b.word) (ht : t.bidegree.2 < q) : defect t = 0 := by
      have same : cut t = w t := dite_eq_left (kept_lower.mpr ht)
      change cut t + (-1 : Int) * w t = 0
      rw [same]
      omega
    have image (t : CutState b q false) : integralSpecialization defect t.val = 0 :=
      integral_preserves_quantum b knot q defect high t.val (kept_lower.mp t.property)
    funext t
    have eq := image t
    unfold defect at eq
    rw [integralSpecialization_add, integralSpecialization_scale, closed] at eq
    simpa only [Int.mul_zero, Int.add_zero] using eq

private theorem embedCut_parity {b : Braid} {q : Int} {upper : Bool} (v : CutState b q upper → Int) :
    (fun t => parity (embedCut v t)) = embedCut (fun t => parity (v t)) := by
  funext t
  unfold embedCut
  split <;> rfl

private theorem embedCut_cast {b : Braid} {q : Int} {upper : Bool} (v : CutState b q upper → Int) :
    (fun t => (embedCut (R := Int) v t : Rat)) = embedCut (fun t => (v t : Rat)) := by
  funext t
  unfold embedCut
  split
  · rfl
  · exact Rat.intCast_zero

private theorem cut_modTwo {b : Braid} {q : Int} {upper : Bool} (v : CutState b q upper → Int) :
    (fun t => parity (cutDifferential integralSpecialization v t)) =
      cutDifferential (monomialComplex b.word).d (fun t => parity (v t)) := by
  funext t
  have eq := modTwo_integralSpecialization (embedCut v)
  change (fun x => parity (integralSpecialization (embedCut v) x)) =
    (monomialComplex b.word).d (fun x => parity (embedCut v x)) at eq
  rw [embedCut_parity] at eq
  exact congrFun eq t.val

private theorem cut_rationalize {b : Braid} {q : Int} {upper : Bool} (v : CutState b q upper → Int) :
    (fun t => (cutDifferential (R := Int) integralSpecialization v t : Rat)) =
      cutDifferential (specializedDifferential b.word).map (fun t => (v t : Rat)) := by
  funext t
  have eq := rationalize_integralSpecialization (embedCut v)
  change (fun x => (integralSpecialization (embedCut v) x : Rat)) =
    specializedDifferential b.word (fun x => (embedCut (R := Int) v x : Rat)) at eq
  rw [embedCut_cast] at eq
  exact congrFun eq t.val

private def binaryCut (b : Braid) (knot : IsKnot b) (q : Int) (upper : Bool) : Pivot.Complex (CutState b q upper) where
  d := cutDifferential (monomialComplex b.word).d
  map_zero := by
    have w : embedCut (Pivot.zero : CutState b q upper → Bool) = Pivot.zero := by
      funext t
      unfold embedCut
      split <;> rfl
    funext t
    simp only [cutDifferential, w, Pivot.Complex.map_zero]
    rfl
  map_add u v := by
    have w : embedCut (Pivot.add u v) = Pivot.add (embedCut u) (embedCut v) := by
      funext t
      unfold embedCut Pivot.add
      by_cases h : kept b q upper t <;> simp [h] <;> rfl
    funext t
    simp only [cutDifferential, w, Pivot.Complex.map_add]
    rfl
  square_zero v := by
    let w (t : CutState b q upper) : Int := if v t then 1 else 0
    have lift : (fun t => parity (w t)) = v := by
      funext t
      dsimp only [w]
      cases v t <;> decide
    rw [← lift, ← cut_modTwo, ← cut_modTwo, integral_cut_square b knot q upper]
    rfl

private def finiteBinaryCut (b : Braid) (knot : IsKnot b) (q : Int) (upper : Bool) : Reduction.FiniteComplex where
  Index := CutState b q upper
  indexDecEq := inferInstance
  nodes := cutStates b q upper
  complete := cutStates_complete
  nodup := cutStates_nodup b q upper
  differential := binaryCut b knot q upper
  degree t := (t.val.bidegree.1, 0)
  shift := by
    intro deg v support t away
    have on {j : CutState b q upper} (mem : v j = true) : j.val.bidegree.1 = deg.1 ∧ deg.2 = 0 := by
      have same : (j.val.bidegree.1, (0 : Int)) = deg := Classical.byContradiction fun h =>
        Bool.false_ne_true ((support j h).symm.trans mem)
      have h : (j.val.bidegree.1, (0 : Int)).1 = deg.1 := congrArg Prod.fst same
      exact ⟨h, (congrArg Prod.snd same).symm⟩
    by_cases qZero : deg.2 = 0
    · have input : Pivot.supportedIn (fun t : State b.word => t.bidegree.1) deg.1 (embedCut v) := by
        intro x outside
        unfold embedCut
        split
        · exact Bool.eq_false_iff.mpr (fun mem => outside (on mem).1)
        · rfl
      exact Reduction.monomial_raises_homological b input t.val (fun h => away (Prod.ext h qZero.symm))
    · have empty : v = Pivot.zero := by
        funext x
        exact Bool.eq_false_iff.mpr (fun mem => qZero (on mem).2)
      rw [empty, Pivot.Complex.map_zero]
      rfl
  columns := Reduction.FiniteComplex.cache (cutStates b q upper) (fun s t => (binaryCut b knot q upper).d (Pivot.basis s) t)
  columns_correct := Reduction.FiniteComplex.cache_correct _ _ cutStates_complete

private theorem rational_cut_boundary (b : Braid) (knot : IsKnot b) (q : Int) (upper : Bool)
    (acyclic : ∀ z, (binaryCut b knot q upper).d z = Pivot.zero → ∃ w, (binaryCut b knot q upper).d w = z)
    (z : CutState b q upper → Rat) (closed : cutDifferential (specializedDifferential b.word).map z = fun _ => 0) :
    ∃ w, cutDifferential (specializedDifferential b.word).map w = z := by
  refine IntegralRank.rational_boundary_of_binary_acyclic (finiteBinaryCut b knot q upper)
    (cutDifferential integralSpecialization) (cutDifferential (specializedDifferential b.word).map)
    (integral_cut_square b knot q upper) ?_ ?_ ?_ cut_modTwo cut_rationalize ?_ acyclic z closed
  · have eq : embedCut (fun _ : CutState b q upper => (0 : Int)) = fun _ => 0 := by
      funext t
      simp [embedCut]
    funext t
    change integralSpecialization (embedCut (fun _ : CutState b q upper => 0)) t.val = 0
    rw [eq, integralSpecialization_zero]
  · intro u v
    change (CutState b q upper → Int) at u v
    have eq : embedCut (fun t => u t + v t) = fun t => embedCut u t + embedCut v t := by
      funext t
      unfold embedCut
      by_cases h : kept b q upper t <;> simp [h]
    funext t
    change integralSpecialization (embedCut (fun x => u x + v x)) t.val =
      integralSpecialization (embedCut u) t.val + integralSpecialization (embedCut v) t.val
    rw [eq, integralSpecialization_add]
  · intro a v
    change (CutState b q upper → Int) at v
    have eq : embedCut (fun t => a * v t) = fun t => a * embedCut v t := by
      funext t
      unfold embedCut
      by_cases h : kept b q upper t <;> simp [h]
    funext t
    change integralSpecialization (embedCut (fun x => a * v x)) t.val =
      a * integralSpecialization (embedCut v) t.val
    rw [eq, integralSpecialization_scale]
  · intro a v
    change (CutState b q upper → Rat) at v
    have eq : embedCut (fun t => a * v t) = RationalFiltration.scale a (embedCut v) := by
      funext t
      unfold embedCut RationalFiltration.scale
      by_cases h : kept b q upper t <;> simp [h, Rat.mul_zero]
    funext t
    change specializedDifferential b.word (embedCut (fun x => a * v x)) t.val =
      a * specializedDifferential b.word (embedCut v) t.val
    rw [eq, (specializedDifferential b.word).map_scale]
    rfl

private theorem embedCut_restrict_eq {R : Type} [OfNat R 0] {b : Braid} {q : Int} {upper : Bool}
    {v : State b.word → R} (off : ∀ t, ¬ kept b q upper t → v t = 0) :
    embedCut (fun t : CutState b q upper => v t.val) = v := by
  funext t
  unfold embedCut
  by_cases h : kept b q upper t
  · exact dite_eq_left h
  · rw [dite_eq_right h, off t h]

private theorem binaryCut_upper_acyclic (b : Braid) (knot : IsKnot b) (q : Int)
    (acyclic : AcyclicAbove (monomialComplex b.word) (fun s => s.bidegree.2) q) :
    ∀ z, (binaryCut b knot q true).d z = Pivot.zero → ∃ w, (binaryCut b knot q true).d w = z := by
  intro z closed
  have high : Above (fun s : State b.word => s.bidegree.2) q (embedCut z) := by
    intro t ht
    exact dite_eq_right (fun h => (Int.not_lt_of_ge (kept_upper.mp h) ht))
  have originalClosed : (monomialComplex b.word).d (embedCut z) = Pivot.zero := by
    funext t
    by_cases h : kept b q true t
    · exact congrFun closed ⟨t,h⟩
    · exact BarNatanConjugation.monomial_filtered high t (Int.lt_of_not_ge (fun ge => h (kept_upper.mpr ge)))
  obtain ⟨w,wHigh,boundary⟩ := acyclic (embedCut z) high originalClosed
  refine ⟨fun t => w t.val, ?_⟩
  have ext : embedCut (fun t : CutState b q true => w t.val) = w :=
    embedCut_restrict_eq (fun t h => wHigh t (Int.lt_of_not_ge (fun ge => h (kept_upper.mpr ge))))
  funext t
  change (monomialComplex b.word).d (embedCut (fun t : CutState b q true => w t.val)) t.val = z t
  rw [ext, boundary]
  exact dite_eq_left t.property

private theorem binaryCut_lower_acyclic (b : Braid) (knot : IsKnot b) (q : Int)
    (acyclic : AcyclicBelow (monomialComplex b.word) (fun s => s.bidegree.2) q) :
    ∀ z, (binaryCut b knot q false).d z = Pivot.zero → ∃ w, (binaryCut b knot q false).d w = z := by
  intro z closed
  let C := monomialComplex b.word
  have high : Above (fun s : State b.word => s.bidegree.2) q (C.d (embedCut z)) :=
    fun t ht => congrFun closed ⟨t,kept_lower.mpr ht⟩
  obtain ⟨v,boundary⟩ := acyclic (embedCut z) high
  let w (t : CutState b q false) := v t.val
  have agree : Above (fun s : State b.word => s.bidegree.2) q (Pivot.add (embedCut w) v) := by
    intro t ht
    change (embedCut w t ^^ v t) = false
    have same : embedCut w t = v t := dite_eq_left (kept_lower.mpr ht)
    rw [same, Bool.xor_self]
  have image := BarNatanConjugation.monomial_filtered agree
  refine ⟨w, ?_⟩
  funext t
  have ht := kept_lower.mp t.property
  have same := image t.val ht
  rw [C.map_add] at same
  change ((C.d (embedCut w) t.val) ^^ C.d v t.val) = false at same
  have target := boundary t.val ht
  change (C.d v t.val ^^ embedCut z t.val) = false at target
  have read : embedCut z t.val = z t := dite_eq_left t.property
  rw [read] at target
  change C.d (embedCut w) t.val = z t
  have xorEq (a b : Bool) : (a ^^ b) = false → a = b := by cases a <;> cases b <;> decide
  exact (xorEq _ _ same).trans (xorEq _ _ target)

/-- Acyclicity of the upper mod-two subcomplex excludes a nonzero
rational class represented at the same cutoff. -/
theorem not_rationalClassAbove_of_acyclicAbove_modTwo (b : Braid) (knot : IsKnot b) (q : Int)
    (acyclic : AcyclicAbove (monomialComplex b.word) (fun s => s.bidegree.2) q) :
    ¬ rationalCanonicalClassAbove b q := by
  rintro ⟨z,high,nonzero⟩
  let D := specializedDifferential b.word
  let v (t : CutState b q true) : Rat := z.val t.val
  have ext : embedCut v = z.val :=
    embedCut_restrict_eq (fun t miss => high t (Int.lt_of_not_ge (fun ge => miss (kept_upper.mpr ge))))
  have closed : cutDifferential D.map v = fun _ => 0 := by
    funext t
    change D (embedCut v) t.val = 0
    rw [ext]
    exact congrFun z.property t.val
  obtain ⟨w,boundary⟩ := rational_cut_boundary b knot q true (binaryCut_upper_acyclic b knot q acyclic) v closed
  apply nonzero
  apply ((specializedComplex b.word).classOf_eq_zero_iff z).mpr
  refine ⟨embedCut w, ?_⟩
  funext t
  change D (embedCut w) t = z.val t
  by_cases keep : kept b q true t
  · exact congrFun boundary ⟨t,keep⟩
  · have below : t.bidegree.2 < q := Int.lt_of_not_ge (fun ge => keep (kept_upper.mpr ge))
    have inputHigh (x : State b.word) (hx : x.bidegree.2 < q) : embedCut w x = 0 :=
      dite_eq_right (fun h => Int.not_lt_of_ge (kept_upper.mp h) hx)
    rw [specialized_preserves_quantum b knot q _ inputHigh t below]
    exact (high t below).symm

private theorem specialized_agrees_below (b : Braid) (knot : IsKnot b) (q : Int)
    (u v : State b.word → Rat) (agree : ∀ t, t.bidegree.2 < q → u t = v t) :
    ∀ t, t.bidegree.2 < q → specializedDifferential b.word u t = specializedDifferential b.word v t := by
  intro t below
  have high (x : State b.word) (hx : x.bidegree.2 < q) : RationalFiltration.sub u v x = 0 := by
    change u x - v x = 0
    rw [agree x hx, Rat.sub_self]
  have off := specialized_preserves_quantum b knot q _ high t below
  rw [(specializedDifferential b.word).map_sub] at off
  change specializedDifferential b.word u t - specializedDifferential b.word v t = 0 at off
  simpa only [Rat.sub_add_cancel, Rat.zero_add] using congrArg (fun x : Rat => x + specializedDifferential b.word v t) off

/-- Acyclicity of the lower mod-two quotient places the rational
canonical class in the upper filtration. -/
theorem rationalClassAbove_of_acyclicBelow_modTwo (b : Braid) (knot : IsKnot b) (q : Int)
    (acyclic : AcyclicBelow (monomialComplex b.word) (fun s => s.bidegree.2) q) :
    rationalCanonicalClassAbove b q := by
  let C := specializedComplex b.word
  let D := specializedDifferential b.word
  let u := canonicalCycle b.word
  let v (t : CutState b q false) : Rat := u.val t.val
  have agrees (t : State b.word) (ht : t.bidegree.2 < q) : embedCut v t = u.val t :=
    dite_eq_left (kept_lower.mpr ht)
  have closed : cutDifferential D.map v = fun _ => 0 := by
    funext t
    change D (embedCut v) t.val = 0
    exact (specialized_agrees_below b knot q _ _ agrees t.val (kept_lower.mp t.property)).trans
      (congrFun u.property t.val)
  obtain ⟨w,hw⟩ := rational_cut_boundary b knot q false (binaryCut_lower_acyclic b knot q acyclic) v closed
  let preimage : C.Cochain := embedCut w
  have uClosed : C.d u.val = C.zero := u.property
  let z : C.Cycle := ⟨C.sub u.val (C.d preimage), by
    rw [C.d_sub, uClosed, C.d_square, C.sub_zero]⟩
  refine ⟨z, ?_, ?_⟩
  · intro t below
    change State b.word at t
    change u.val t - 1 * D (embedCut w) t = 0
    have eq : D (embedCut w) t = u.val t := congrFun hw ⟨t,kept_lower.mpr below⟩
    rw [Rat.one_mul, eq,Rat.sub_self]
  · have same : C.classOf u = C.classOf z := (C.classOf_eq_iff u z).mpr
      ⟨preimage, (C.sub_sub_cancel u.val (C.d preimage)).symm⟩
    exact fun eq => canonicalCycle_nonzero b.word (same.trans eq)

open RationalFiltration (Linear Filtered zero add scale)

/-- The rational upper cut admits a linear right inverse on its
boundary space, defined on all cochains and valued in the cut. -/
theorem exists_linear_upper_boundary_preimages (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    ∃ H : Linear (State b.word),
      (∀ v, Filtered (fun s => s.bidegree.2) cutoff (H v)) ∧
      ∀ w, Filtered (fun s => s.bidegree.2) cutoff w →
        specializedDifferential b.word (H (specializedDifferential b.word w)) =
          specializedDifferential b.word w := by
  let A := CutState b cutoff true
  let D := specializedDifferential b.word
  let includeCut : Linear A (State b.word) := {
    map := embedCut
    map_add u v := by
      funext t
      by_cases inside : kept b cutoff true t <;> simp [embedCut,inside,add,Rat.zero_add]
    map_scale a v := by
      funext t
      by_cases inside : kept b cutoff true t <;> simp [embedCut,inside,scale,Rat.mul_zero] }
  let restrictCut : Linear (State b.word) A :=
    ⟨fun v t => v t.val,fun _ _ => rfl,fun _ _ => rfl⟩
  let d := restrictCut.comp (D.comp includeCut)
  have inclHigh (v : A → Rat) : Filtered (fun s : State b.word => s.bidegree.2) cutoff (includeCut v) := by
    intro t ht
    exact dite_eq_right (fun test => (Int.not_lt_of_ge (kept_upper.mp test)) ht)
  have roundtrip (z : State b.word → Rat) (high : Filtered (fun s => s.bidegree.2) cutoff z) :
      includeCut (restrictCut z) = z :=
    embedCut_restrict_eq (fun t miss => high t (Int.lt_of_not_ge (fun ge => miss (kept_upper.mpr ge))))
  have chain (v : A → Rat) : includeCut (d v) = D (includeCut v) :=
    roundtrip _ (specialized_preserves_quantum b knot cutoff _ (inclHigh v))
  have square (v : A → Rat) : d (d v) = zero := by
    change restrictCut (D (includeCut (d v))) = zero
    rw [chain,specializedDifferential_square,restrictCut.map_zero]
  have graded : RationalFiltration.Graded (fun _ : A => 0) (fun _ : A => 0) d := by
    intro levels v supported t outside
    have eq : v = zero := funext (fun x => supported x outside)
    rw [eq,d.map_zero]
    rfl
  obtain ⟨c,_⟩ := RationalFiltration.exists_graded_contraction (cutStates b cutoff true)
    cutStates_complete (cutStates_nodup b cutoff true) (fun _ => 0) d square graded
  let H := includeCut.comp (c.homotopy.comp restrictCut)
  refine ⟨H,fun v => inclHigh _,?_⟩
  intro w wHigh
  let z := D w
  have high : Filtered (fun s => s.bidegree.2) cutoff z :=
    specialized_preserves_quantum b knot cutoff w wHigh
  have closed : D z = zero := specializedDifferential_square w
  let v := restrictCut z
  have vClosed : d v = zero := by
    change restrictCut (D (includeCut (restrictCut z))) = zero
    rw [roundtrip z high,closed,restrictCut.map_zero]
  have reducedBoundary : d (restrictCut w) = v := by
    change restrictCut (D (includeCut (restrictCut w))) = restrictCut z
    rw [roundtrip w wHigh]
  have proj : c.project v = zero := by
    rw [← reducedBoundary,c.boundary]
  have id := c.identity v
  rw [vClosed, c.homotopy.map_zero,proj,RationalFiltration.add_zero,RationalFiltration.add_zero] at id
  change D (includeCut (c.homotopy v)) = z
  rw [← chain,id]
  exact roundtrip z high

/-- On an acyclic rational upper cut, preimages of cycles can be
chosen by one linear map that stays inside the cut. -/
theorem exists_linear_upper_preimages (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (acyclic : RationalFiltration.AcyclicAbove (fun s : State b.word => s.bidegree.2)
      (specializedDifferential b.word) cutoff) :
    ∃ H : Linear (State b.word),
      (∀ v, Filtered (fun s => s.bidegree.2) cutoff (H v)) ∧
      ∀ z, Filtered (fun s => s.bidegree.2) cutoff z →
        specializedDifferential b.word z = zero → specializedDifferential b.word (H z) = z := by
  obtain ⟨H,stays,preimage⟩ := exists_linear_upper_boundary_preimages b knot cutoff
  refine ⟨H,stays,fun z high closed => ?_⟩
  obtain ⟨w,wHigh,bounds⟩ := acyclic z high closed
  rw [← bounds]
  exact preimage w wHigh

end Jones.Khovanov.RationalBarNatan
