import Proofs.KhovanovRationalLeadingPivot
import Proofs.KhovanovRationalHomologyDimension

/-! A finite rational homology basis with both a homogeneous lift for
each coordinate and a degree-preserving coordinate readout. -/

namespace Jones.Khovanov.RationalHomology

open RationalFiltration (Linear Cochain basisVector)
open RationalBarNatan (ofLinear)

/-- The faithful cochain coordinates vanish outside the given bidegree. -/
def Complex.SupportedIn (C : Complex) (degree : C.Index → Int × Int) (q : Int × Int) (u : C) : Prop :=
  ∀ t, degree t ≠ q → C.coeff u t = 0

/-- A nonzero homology class admits a cycle in the specified bidegree. -/
def Complex.HasNonzeroClassInDegree (C : Complex) (degree : C.Index → Int × Int) (q : Int × Int) : Prop :=
  ∃ z : C.Cycle, C.SupportedIn degree q z.val ∧ C.classOf z ≠ C.zeroClass

/-- Finite coordinates and homogeneous cycle representatives for the
given bidegree table. -/
structure HomogeneousHomologyBasis (C : Complex) (degree : C.Index → Int × Int) (table : BigradedBasis) where
  size : Nat
  degrees : Fin size → Int × Int
  table_perm : (List.ofFn degrees).Perm table
  coordinates : LinearCoordinates C.Homology (Fin size) C.combineClasses
  representative : ∀ i, ∃ z : C.Cycle,
    coordinates.read (C.classOf z) = basisVector i ∧ C.SupportedIn degree (degrees i) z.val
  read_supported : ∀ q (z : C.Cycle), C.SupportedIn degree q z.val →
    ∀ i, degrees i ≠ q → coordinates.read (C.classOf z) i = 0

namespace HomogeneousHomologyBasis

variable {A B : Complex} {s : A.Index → Int × Int} {t : B.Index → Int × Int}
variable {table table' : BigradedBasis}

def permuteTable (basis : HomogeneousHomologyBasis A s table) (perm : table.Perm table') :
    HomogeneousHomologyBasis A s table' where
  size := basis.size
  degrees := basis.degrees
  table_perm := basis.table_perm.trans perm
  coordinates := basis.coordinates
  representative := basis.representative
  read_supported := basis.read_supported

/-- Transport a homogeneous basis along inverse maps on homology
whose two chain maps preserve support in each bidegree. -/
def transport (basis : HomogeneousHomologyBasis A s table) (f : ChainMap A B) (g : ChainMap B A)
    (gf : ∀ z, g.homology (f.homology z) = z) (fg : ∀ z, f.homology (g.homology z) = z)
    (support_f : ∀ q u, A.SupportedIn s q u → B.SupportedIn t q (f u))
    (support_g : ∀ q u, B.SupportedIn t q u → A.SupportedIn s q (g u)) :
    HomogeneousHomologyBasis B t table where
  size := basis.size
  degrees := basis.degrees
  table_perm := basis.table_perm
  coordinates := {
    read := fun z => basis.coordinates.read (g.homology z)
    injective := by
      intro u v same
      exact (fg u).symm.trans ((congrArg f.homology (basis.coordinates.injective same)).trans (fg v))
    surjective := by
      intro c
      obtain ⟨z, reads⟩ := basis.coordinates.surjective c
      exact ⟨f.homology z, (congrArg basis.coordinates.read (gf z)).trans reads⟩
    read_combine := by
      intro u a v i
      rw [g.homology_combine, basis.coordinates.read_combine] }
  representative i := by
    obtain ⟨z, reads, support⟩ := basis.representative i
    refine ⟨f.cycle z, ?_, support_f _ z.val support⟩
    change basis.coordinates.read (g.homology (f.homology (A.classOf z))) = _
    rw [gf, reads]
  read_supported q z support i away :=
    basis.read_supported q (g.cycle z) (support_g q z.val support) i away

/-- Membership in the degree table is equivalent to the existence of
a nonzero class with a representative supported in that bidegree. -/
theorem mem_table_iff (basis : HomogeneousHomologyBasis A s table) (q : Int × Int) :
    q ∈ table ↔ A.HasNonzeroClassInDegree s q := by
  constructor
  · intro member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (basis.table_perm.mem_iff.mpr member)
    obtain ⟨z, reads, support⟩ := basis.representative i
    refine ⟨z, support, fun eq => ?_⟩
    rw [eq, basis.coordinates.read_zeroClass] at reads
    have atI := congrFun reads i
    simp [basisVector] at atI
  · rintro ⟨z,support,nonzero⟩
    apply Classical.byContradiction
    intro missing
    apply nonzero
    apply basis.coordinates.injective
    rw [basis.coordinates.read_zeroClass]
    funext i
    exact basis.read_supported q z support i
      (fun eq => missing (basis.table_perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i,eq⟩)))

theorem hasRank (basis : HomogeneousHomologyBasis A s table) : A.HasRank table.length := by
  have length : basis.size = table.length := by simpa only [List.length_ofFn] using basis.table_perm.length_eq
  exact length ▸ ⟨basis.coordinates⟩

/-- The basis vectors of a finite zero differential are homogeneous
cycle representatives. -/
def ofZero {α : Type} [DecidableEq α] (d : Linear α) (square : ∀ v, d (d v) = RationalFiltration.zero)
    (vanishes : ∀ v, d v = RationalFiltration.zero) (degree : α → Int × Int)
    (nodes : List α) (complete : ∀ s, s ∈ nodes) (nodup : nodes.Nodup) :
    HomogeneousHomologyBasis (ofLinear d square) degree (nodes.map degree) := by
  let C := ofLinear d square
  let index (i : Fin nodes.length) := nodes[i]
  have index_injective : Function.Injective index := by
    intro i j same
    exact Fin.ext ((nodup.getElem_inj).mp same)
  have index_surjective : Function.Surjective index := by
    intro t
    obtain ⟨i, hi, ht⟩ := List.mem_iff_getElem.mp (complete t)
    exact ⟨⟨i,hi⟩, ht⟩
  let read (cycle : C.Cycle) (i : Fin nodes.length) : Rat := cycle.val (index i)
  have dZero (u : C) : C.d u = C.zero := vanishes u
  refine {
    size := nodes.length
    degrees := fun i => degree (index i)
    table_perm := ?_
    coordinates := {
      read := Quotient.lift read (fun u v ⟨w, hw⟩ => ?_)
      injective := ?_
      surjective := ?_
      read_combine := ?_ }
    representative := ?_
    read_supported := ?_ }
  · rw [show (fun i => degree (index i)) = degree ∘ (fun i : Fin nodes.length => nodes[i]) from rfl,
      ← List.map_ofFn]
    change (List.map degree (List.ofFn (fun i : Fin nodes.length => nodes[i.val]))).Perm (List.map degree nodes)
    rw [List.ofFn_getElem]
  · have eq : u.val = v.val := (C.sub_eq_zero_iff u.val v.val).mp ((dZero w).symm.trans hw).symm
    exact congrArg read (Subtype.ext eq)
  · intro u v
    refine Quotient.inductionOn₂ u v fun x y eq => ?_
    apply congrArg C.classOf
    apply Subtype.ext
    change (x.val : Cochain α) = y.val
    funext t
    obtain ⟨i, rfl⟩ := index_surjective t
    exact congrFun eq i
  · intro c
    let inverse (s : α) : Fin nodes.length := Classical.choose (index_surjective s)
    have inverse_index (i : Fin nodes.length) : inverse (index i) = i :=
      index_injective (Classical.choose_spec (index_surjective (index i)))
    let v : C := fun s => c (inverse s)
    refine ⟨C.classOf ⟨v,dZero v⟩, ?_⟩
    funext i
    exact congrArg c (inverse_index i)
  · intro u a v i
    exact Quotient.inductionOn₂ u v (fun _ _ => rfl)
  · intro i
    let v : C := basisVector (index i)
    refine ⟨⟨v,dZero v⟩, ?_, ?_⟩
    · funext j
      change (if index j = index i then (1 : Rat) else 0) = if j = i then 1 else 0
      by_cases same : j = i
      · subst j
        simp
      · have different : index j ≠ index i := fun eq => same (index_injective eq)
        simp [same,different]
    · intro t away
      exact ite_eq_right (fun eq => away (congrArg degree eq))
  · intro q z support i away
    exact support (index i) away

/-- Re-express the degree condition by an equal degree function. -/
def changeDegree (basis : HomogeneousHomologyBasis A s table) {s' : A.Index → Int × Int}
    (same : s = s') : HomogeneousHomologyBasis A s' table := same ▸ basis


/-- Equivalent presentations of a linear differential have the same homogeneous basis. -/
def ofLinearMapEq {α : Type} {d e : Linear α}
    {ds : ∀ v, d (d v) = RationalFiltration.zero} {es : ∀ v, e (e v) = RationalFiltration.zero} {degree : α → Int × Int} {table : BigradedBasis}
    (same : ∀ v, d v = e v) (basis : RationalHomology.HomogeneousHomologyBasis (ofLinear d ds) degree table) :
    RationalHomology.HomogeneousHomologyBasis (ofLinear e es) degree table := by
  cases d
  cases e
  have eq := funext same
  cases eq
  exact basis


end HomogeneousHomologyBasis

end Jones.Khovanov.RationalHomology

namespace Jones.Khovanov.RationalFiltration.Pivot

open RationalHomology (HomogeneousHomologyBasis ChainMap)

variable {α : Type} [DecidableEq α] {d : Linear α} (e : Pivot d)
variable {weight degree : α → Int} {table : BigradedBasis}
variable (least : RaisesBy weight weight (weight e.target - weight e.source) d)
variable (ordered : weight e.source ≤ weight e.target)
variable (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = zero)

/-- A unit pivot leaves the homogeneous basis of the leading homology
unchanged under its induced inclusion and retraction. -/
def restoreLeadingBasis (same : weight e.source = weight e.target)
    (graded : GradedStep degree degree 1 d)
    (basis : HomogeneousHomologyBasis (e.leadingRemainder least ordered square)
      (fun s => (degree s.val, 2 * weight s.val)) table) :
    HomogeneousHomologyBasis (leadingComplex weight d filtered square) (fun s => (degree s, 2 * weight s)) table :=
  basis.transport (e.leadingInclusion least ordered filtered square) (e.leadingRetraction least ordered filtered square)
    (ChainMap.homology_comp_cancel _ _ (e.leadingRetract_include least ordered filtered square))
    (e.leadingInclude_retract_homology least ordered filtered square same)
    (fun _ _ => leading_bidegree (e.inclusion_gradedStep graded))
    (fun _ _ => leading_bidegree (e.retraction_gradedStep graded))

omit [DecidableEq α] in
private theorem leading_constant {β : Type} (f : Linear α β) (v : Cochain α) :
    f.leading (fun _ => 0) (fun _ => 0) v = f v := by
  have proj : weightProjection (fun _ => 0) 0 v = v := funext (fun _ => ite_eq_left rfl)
  funext t
  change f (weightProjection (fun _ => 0) 0 v) t = f v t
  rw [proj]

omit [DecidableEq α] in
private theorem constant_filtered {β : Type} (f : Linear α β) :
    RaisesBy (fun _ => 0) (fun _ => 0) 0 f := by
  intro p v supported t below
  change (0 : Int) < p + 0 at below
  have vZero : v = zero := funext (fun s => supported s (by change (0 : Int) < p; omega))
  rw [vZero, f.map_zero]
  rfl

/-- At H = 1 each pivot pair is contractible. The restored basis has
the same homological degrees as the basis of the remainder. -/
def restoreUnderlyingBasis (graded : GradedStep degree degree 1 d)
    (basis : HomogeneousHomologyBasis (RationalBarNatan.ofLinear e.reduced (e.reduced_square square))
      (fun s => (degree s.val, 0)) table) :
    HomogeneousHomologyBasis (RationalBarNatan.ofLinear d square) (fun s => (degree s, 0)) table := by
  let leadingBasis : HomogeneousHomologyBasis
      (e.leadingRemainder (weight := fun _ => 0) (constant_filtered d) (Int.le_refl 0) square)
      (fun s => (degree s.val, 0)) table :=
    HomogeneousHomologyBasis.ofLinearMapEq (fun v => (leading_constant e.reduced v).symm) basis
  let restored := e.restoreLeadingBasis (constant_filtered d) (Int.le_refl 0) (constant_filtered d)
    square rfl graded leadingBasis
  exact HomogeneousHomologyBasis.ofLinearMapEq (leading_constant d) restored


end Jones.Khovanov.RationalFiltration.Pivot

namespace Jones.Khovanov.RationalBarNatan

open RationalFiltration
open UnreducedCube (rationalReducedCorrection)

variable {n : Nat} {word : BraidWord n}

private theorem leading_specialized (v : Cochain (ConcreteCube.State word)) :
    (specializedDifferential word).leading sliceWeight sliceWeight v = ReducedScalars.rationalLinear word v := by
  let d := ReducedScalars.rationalLinear word
  let δ := rationalReducedCorrection word
  have ordinary : Graded sliceWeight sliceWeight d := by
    have graded : GradedStep sliceWeight sliceWeight 0 d := by
      apply GradedStep.ofColumns (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)
      intro s t away
      exact ordinaryColumn_weight s t (by simpa only [Int.add_zero] using away)
    intro levels u supported t away
    exact graded levels u (fun s hs => supported s (by simpa only [Int.add_zero] using hs)) t away
  have correction : RaisesBy sliceWeight sliceWeight 1 δ := by
    apply (raisesBy_iff_columns (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)).mpr
    intro s t below
    exact correctionColumn_weight s t (by omega)
  change add (d.leading sliceWeight sliceWeight v) (δ.leading sliceWeight sliceWeight v) = d v
  rw [Linear.leading_eq_of_graded ordinary, Linear.leading_eq_zero_of_raises correction, add_zero]

private theorem ofLinear_eq_of_map {α : Type} (d e : Linear α)
    (ds : ∀ v, d (d v) = zero) (es : ∀ v, e (e v) = zero)
    (same : ∀ v, d v = e v) : ofLinear d ds = ofLinear e es := by
  cases d
  cases e
  have eq := funext same
  cases eq
  rfl

/-- The leading specialization in the pivot construction is the
original signed reduced differential. -/
theorem leadingComplex_eq_reduced (word : BraidWord n) :
    leadingComplex sliceWeight (specializedDifferential word)
      specializedDifferential_preserves specializedDifferential_square = reducedComplex word := by
  exact ofLinear_eq_of_map _ _ _ _ leading_specialized

/-- Identify the homogeneous leading basis with the homogeneous basis
of the signed reduced braid complex. -/
def leadingBasis_toReduced {table : BigradedBasis}
    (basis : RationalHomology.HomogeneousHomologyBasis
      (leadingComplex sliceWeight (specializedDifferential word)
        specializedDifferential_preserves specializedDifferential_square)
      (fun s => (s.bidegree.1, 2 * sliceWeight s)) table) :
    RationalHomology.HomogeneousHomologyBasis (reducedComplex word)
      (fun s => (s.bidegree.1, 2 * sliceWeight s)) table :=
  RationalHomology.HomogeneousHomologyBasis.ofLinearMapEq leading_specialized basis


end Jones.Khovanov.RationalBarNatan
