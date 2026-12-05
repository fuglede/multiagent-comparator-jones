import Proofs.KhovanovReduction
import Proofs.KhovanovFilteredPivot

/-! Cancel a filtered complex by pivots of minimum quantum increase. -/

namespace Jones.Khovanov.Pivot

variable {α : Type}

/-- Homology with exactly one Boolean coordinate. -/
structure OneCoordinate (d : Complex α) where
  coordinate : d.Homology → Bool
  representative : Bool → d.Homology
  coordinate_rep : ∀ c, coordinate (representative c) = c
  rep_coordinate : ∀ h, representative (coordinate h) = h

namespace OneCoordinate

variable {d : Complex α}

/-- Pivot cancellation preserves the single homology coordinate. -/
def cancel [DecidableEq α] (h : OneCoordinate d) (e : Entry d) : OneCoordinate e.reduced where
  coordinate x := h.coordinate (e.onHomology x)
  representative c := e.fromHomology (h.representative c)
  coordinate_rep c := by rw [e.onHomology_fromHomology, h.coordinate_rep]
  rep_coordinate x := by rw [h.rep_coordinate, e.fromHomology_onHomology]

/-- If the differential vanishes, a single homology coordinate forces a single basis index. -/
theorem singleton_basis [DecidableEq α] (h : OneCoordinate d) (nodes : List α)
    (nd : nodes.Nodup) (complete : ∀ s, s ∈ nodes) (vanishes : ∀ v, d.d v = zero) :
    ∃ a, nodes = [a] := by
  let encode (v : Vector α) : Bool := h.coordinate (Quotient.mk _ ⟨v, vanishes v⟩)
  have injective : Function.Injective encode := by
    intro v w eq
    let hv : d.Homology := Quotient.mk _ ⟨v, vanishes v⟩
    let hw : d.Homology := Quotient.mk _ ⟨w, vanishes w⟩
    have he : hv = hw := (h.rep_coordinate hv).symm.trans
      ((congrArg h.representative eq).trans (h.rep_coordinate hw))
    obtain ⟨z, boundary⟩ := Quotient.exact he
    change d.d z = add v w at boundary
    rw [vanishes z] at boundary
    funext a
    have ha : false = (v a ^^ w a) := congrFun boundary a
    cases hv : v a <;> cases hw : w a <;> simp_all
  cases nodes with
  | nil =>
    have allEqual (x y : d.Cycle) : x = y := by
      apply Subtype.ext
      funext a
      exact (List.not_mem_nil (complete a)).elim
    have equal : h.representative false = h.representative true := by
      refine Quotient.inductionOn₂ (h.representative false) (h.representative true) (fun x y => ?_)
      exact congrArg (Quotient.mk _) (allEqual x y)
    exact (Bool.false_ne_true ((h.coordinate_rep false).symm.trans
      ((congrArg h.coordinate equal).trans (h.coordinate_rep true)))).elim
  | cons a rest =>
    cases rest with
    | nil => exact ⟨a, rfl⟩
    | cons b rest =>
      have ne : a ≠ b := fun he => (List.nodup_cons.mp nd).1 (he ▸ List.mem_cons_self)
      have nzA : zero ≠ (basis a : Vector α) := by
        intro he
        have ha := congrFun he a
        simp [zero, basis] at ha
      have nzB : zero ≠ (basis b : Vector α) := by
        intro he
        have hb := congrFun he b
        simp [zero, basis] at hb
      have distinct : (basis a : Vector α) ≠ basis b := by
        intro he
        have hb := congrFun he b
        simp [basis, ne] at hb
      cases hz : encode zero <;> cases ha : encode (basis a) <;> cases hb : encode (basis b) <;>
        first | exact (nzA (injective (hz.trans ha.symm))).elim
              | exact (nzB (injective (hz.trans hb.symm))).elim
              | exact (distinct (injective (ha.trans hb.symm))).elim

end OneCoordinate

/-- The bidegrees of a canceled pair in the filtered basis. -/
structure QuantumPair where
  source : Int × Int
  target : Int × Int
  adjacent : target.1 = source.1 + 1
  quantumRise : source.2 + 2 ≤ target.2

def QuantumPair.degrees (p : QuantumPair) : List (Int × Int) := [p.source, p.target]

/-- A cocycle functional detecting the given class at its last nonzero filtration level. -/
structure FilteredEvaluation (d : Complex α) (grade : α → Int) (q : Int) (h : d.Homology) where
  evaluate : Vector α → Bool
  linear : ∀ u v, evaluate (add u v) = (evaluate u ^^ evaluate v)
  boundary : ∀ v, evaluate (d.d v) = false
  above : ∀ {v}, Above grade (q + 1) v → evaluate v = false
  detects : ∀ (v : d.Cycle), Quotient.mk _ v = h → evaluate v.val = true

private theorem basis_in_degree [DecidableEq α] (grade : α → Int) (s : α) :
    supportedIn grade (grade s) (basis s) := by
  intro t no
  have ne : s ≠ t := fun eq => no (congrArg grade eq.symm)
  simp [basis, ne]

/-- A nonzero homogeneous differential entry joins consecutive homological degrees. -/
theorem degree_nonzero [DecidableEq α] {d : Complex α} {grade : α → Int}
    (shift : RaisesDegree grade d) {s t : α} (nonzero : d.d (basis s) t = true) :
    grade t = grade s + 1 := by
  apply Classical.byContradiction
  intro no
  exact Bool.false_ne_true ((shift (basis_in_degree grade s) t no).symm.trans nonzero)

/-- A nonzero entry respects the lower bound on filtration increase. -/
theorem gap_nonzero [DecidableEq α] {d : Complex α} {grade : α → Int} {step : Int}
    (shift : RaisesFiltration grade step d) {s t : α} (nonzero : d.d (basis s) t = true) :
    step ≤ grade t - grade s := by
  apply Int.le_of_not_gt
  intro below
  exact Bool.false_ne_true ((shift (basis_above grade s) t (by omega)).symm.trans nonzero)

private theorem exists_least {P : Nat → Prop} (existsP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := existsP
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := earlier
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_gt (fun hm => earlier ⟨m, hm, hp⟩)⟩

private theorem minimum_pivot [DecidableEq α] {d : Complex α} {grade : α → Int × Int}
    (adjacent : RaisesDegree (fun a => (grade a).1) d)
    (shift : RaisesFiltration (fun a => (grade a).2) 2 d)
    (nonzero : ∃ s t, d.d (basis s) t = true) :
    ∃ e : Entry d, ∀ s t, d.d (basis s) t = true →
      (grade e.target).2 - (grade e.source).2 ≤ (grade t).2 - (grade s).2 := by
  let P (k : Nat) := ∃ s t, d.d (basis s) t = true ∧ k = ((grade t).2 - (grade s).2).toNat
  have w : ∃ k, P k := by
    obtain ⟨s,t,h⟩ := nonzero
    exact ⟨_,s,t,h,rfl⟩
  obtain ⟨k, ⟨s,t,h,gap⟩, least⟩ := exists_least w
  have adj := degree_nonzero adjacent h
  let e : Entry d := ⟨s,t,fun eq => by rw [eq] at adj; omega,h⟩
  refine ⟨e, fun a b nz => ?_⟩
  have order := least _ ⟨a,b,nz,rfl⟩
  have lower := gap_nonzero shift h
  have lower' := gap_nonzero shift nz
  change (grade t).2 - (grade s).2 ≤ (grade b).2 - (grade a).2
  omega

/-- Columnwise bounds on a finite basis give the same bound on the differential. -/
theorem differential_raises_from_columns [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) {d : Complex α} {grade : α → Int} {step : Int}
    (columns : ∀ s t, d.d (basis s) t = true → step ≤ grade t - grade s) :
    RaisesFiltration grade step d := by
  intro q v h t below
  rw [Reduction.FiniteComplex.differential_columns nodes nd complete, ← Linearization.sum_false nodes]
  apply Linearization.sum_congr
  intro s _
  cases atEntry : d.d (basis s) t with
  | false => simp
  | true =>
    have gap := columns s t atEntry
    have hq : grade s < q := by omega
    simp [h s hq]

private theorem pairWithin (fuel : Nat) {α : Type} [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) (bound : nodes.length ≤ fuel) {d : Complex α}
    (grade : α → Int × Int) (h : OneCoordinate d)
    (adjacent : RaisesDegree (fun a => (grade a).1) d)
    (shift : RaisesFiltration (fun a => (grade a).2) 2 d)
    {x : d.Homology} (hn : x ≠ d.zeroClass)
    (hx : d.classInDegree (fun a => (grade a).1) 0 x) :
    ∃ (q : Int) (pairs : List QuantumPair),
      (nodes.map grade).Perm ((0,q) :: pairs.flatMap QuantumPair.degrees) ∧
        (∀ r, d.classAbove (fun a => (grade a).2) r x ↔ r ≤ q) ∧
        Nonempty (FilteredEvaluation d (fun a => (grade a).2) q x) := by
  by_cases nonzero : ∃ s t, d.d (basis s) t = true
  · obtain ⟨e, minGap⟩ := minimum_pivot adjacent shift nonzero
    have len := e.remaining_length nodes nd (complete e.source) (complete e.target)
    have edge := degree_nonzero adjacent e.nonzero
    have rise := gap_nonzero shift e.nonzero
    let step := (grade e.target).2 - (grade e.source).2
    have tight : RaisesFiltration (fun a => (grade a).2) step d :=
      differential_raises_from_columns nodes nd complete minGap
    have next : RaisesFiltration (fun a : e.Surviving => (grade a.val).2) 2 e.reduced := by
      intro q v given t below
      have result := e.reduced_raises_filtration (grade := fun a => (grade a).2) (Int.le_refl step) tight given
      exact result t (by change (grade t.val).2 < q + step; change (grade t.val).2 < q + 2 at below; omega)
    cases fuel with
    | zero => omega
    | succ k =>
      have lowerNonzero : e.fromHomology x ≠ e.reduced.zeroClass := by
        intro eq
        apply hn
        have he := congrArg e.onHomology (eq.trans e.fromHomology_zeroClass.symm)
        exact (e.onHomology_fromHomology x).symm.trans (he.trans (e.onHomology_fromHomology _))
      obtain ⟨survivor,pairs,hp,atSurvivor,⟨eval⟩⟩ := pairWithin k (α := e.Surviving)
        (e.remaining nodes) (e.remaining_nodup nodes nd)
        (fun a => (e.mem_remaining nodes a).mpr (complete a.val)) (by omega) (fun a => grade a.val)
        (h.cancel e) (e.reduced_raises_degree edge adjacent) next lowerNonzero (e.fromHomology_degree edge adjacent hx)
      have perm := (e.remaining_perm nodes nd (complete e.source) (complete e.target)).map grade
      rw [List.map_cons, List.map_cons, List.map_map] at perm
      refine ⟨survivor,⟨grade e.source,grade e.target,edge,by omega⟩ :: pairs, ?_, ?_, ?_⟩
      · exact (perm.trans (.cons _ (.cons _ hp))).trans
          ((List.Perm.cons _ (.swap (0,survivor) (grade e.target) _)).trans
            (.swap (0,survivor) (grade e.source) _))
      · intro r
        exact (e.classAbove_cancel_iff (grade := fun a => (grade a).2) (q := r)
          (Int.le_refl step) tight x).trans (atSurvivor r)
      · refine ⟨{ evaluate := fun v => eval.evaluate (e.retract v)
                  linear := fun u v => by rw [e.retract_add, eval.linear]
                  boundary := fun v => by rw [e.retract_chain, eval.boundary]
                  above := fun hv => eval.above (e.retract_above (Int.le_refl step) tight hv)
                  detects := ?_ }⟩
        intro v rep
        let lowered : e.reduced.Cycle := ⟨e.retract v.val, by
          rw [← e.retract_chain, v.property, e.retract_zero]⟩
        exact eval.detects lowered (congrArg e.fromHomology rep)
  · have zeroD (v : Vector α) : d.d v = zero := by
      funext t
      rw [Reduction.FiniteComplex.differential_columns nodes nd complete]
      have atEntry (s : α) : d.d (basis s) t = false := Bool.eq_false_iff.mpr (fun hz => nonzero ⟨s,t,hz⟩)
      simp [atEntry, zero]
    obtain ⟨s, rfl⟩ := h.singleton_basis nodes nd complete zeroD
    have hs : (grade s).1 = 0 := by
      apply Classical.byContradiction
      intro notZero
      obtain ⟨v, hv, eq⟩ := hx
      have value : v.val = zero := by
        funext a
        have same := List.mem_singleton.mp (complete a)
        subst a
        exact hv s notZero
      exact hn (eq.symm.trans (congrArg (Quotient.mk _) (Subtype.ext value)))
    have pair : grade s = (0,(grade s).2) := Prod.ext hs rfl
    refine ⟨(grade s).2, [], ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_nil, pair]
      exact .refl _
    · intro r
      constructor
      · rintro ⟨v,hv,eq⟩
        apply Int.le_of_not_gt
        intro exceeds
        have value : v.val = zero := by
          funext a
          have same := List.mem_singleton.mp (complete a)
          subst a
          exact hv s exceeds
        exact hn (eq.symm.trans (congrArg (Quotient.mk _) (Subtype.ext value)))
      · intro below
        obtain ⟨v,_,eq⟩ := hx
        refine ⟨v, ?_, eq⟩
        intro a exceeds
        have same := List.mem_singleton.mp (complete a)
        subst a
        exact (Int.not_lt_of_ge below exceeds).elim
    · refine ⟨{ evaluate := fun v => v s
                linear := fun _ _ => rfl
                boundary := fun v => congrFun (zeroD v) s
                above := fun hv => hv s (by change (grade s).2 < (grade s).2 + 1; omega)
                detects := ?_ }⟩
      intro v rep
      cases value : v.val s with
      | true => rfl
      | false =>
        have vanishes : v.val = zero := by
          funext a
          have same := List.mem_singleton.mp (complete a)
          subst a
          exact value
        exact (hn (rep.symm.trans (congrArg (Quotient.mk _) (Subtype.ext vanishes)))).elim
termination_by fuel

/-- Minimum-gap cancellation also produces a filtered cocycle functional for the survivor. -/
theorem degree_pairing_with_evaluation [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) {d : Complex α} (grade : α → Int × Int)
    (h : OneCoordinate d) (adjacent : RaisesDegree (fun a => (grade a).1) d)
    (shift : RaisesFiltration (fun a => (grade a).2) 2 d) {x : d.Homology}
    (hn : x ≠ d.zeroClass) (hx : d.classInDegree (fun a => (grade a).1) 0 x) :
    ∃ (q : Int) (pairs : List QuantumPair),
      (nodes.map grade).Perm ((0,q) :: pairs.flatMap QuantumPair.degrees) ∧
        (∀ r, d.classAbove (fun a => (grade a).2) r x ↔ r ≤ q) ∧
        Nonempty (FilteredEvaluation d (fun a => (grade a).2) q x) :=
  pairWithin nodes.length nodes nd complete (Nat.le_refl _) grade h adjacent shift hn hx

/-- In a filtered finite complex with one surviving homology coordinate,
every basis degree except one lies in a quantum-raising cancellation pair.
The survivor's quantum degree is the filtration level of the nonzero class. -/
theorem degree_pairing [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) {d : Complex α} (grade : α → Int × Int)
    (h : OneCoordinate d) (adjacent : RaisesDegree (fun a => (grade a).1) d)
    (shift : RaisesFiltration (fun a => (grade a).2) 2 d) {x : d.Homology}
    (hn : x ≠ d.zeroClass) (hx : d.classInDegree (fun a => (grade a).1) 0 x) :
    ∃ (q : Int) (pairs : List QuantumPair),
      (nodes.map grade).Perm ((0,q) :: pairs.flatMap QuantumPair.degrees) ∧
        ∀ r, d.classAbove (fun a => (grade a).2) r x ↔ r ≤ q := by
  obtain ⟨q,pairs,hp,levels,_⟩ := degree_pairing_with_evaluation nodes nd complete grade h adjacent shift hn hx
  exact ⟨q,pairs,hp,levels⟩

end Jones.Khovanov.Pivot
