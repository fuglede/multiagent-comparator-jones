import Proofs.KhovanovMirrorUnreduced
import Proofs.KhovanovMirrorHomology
import Proofs.KhovanovRationalBarNatanFreeRank
import Proofs.KhovanovRationalHomologyDimension

/-! The signed unreduced pairing over the rationals detects nonzero
homology classes and preserves total rank under mirroring. -/

namespace Jones.Khovanov.MirrorCube

open UnreducedCube (State states mem_states states_nodup rationalDifferential signedCoefficient rationalLinear)
open RationalFiltration (Linear Cochain add sub scale zero basisVector)
open RationalBarNatan (unreducedComplex)
open RationalHomology (Complex LinearCoordinates)

variable {n : Nat} {w : BraidWord n}

private theorem mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem sum_add (ls : List α) (f g : α → Rat) :
    (ls.map fun t => f t + g t).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => simp [Rat.zero_add]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ac_rfl

private theorem sum_scale (ls : List α) (a : Rat) (f : α → Rat) :
    (ls.map fun t => a * f t).sum = a * (ls.map f).sum := by
  induction ls with
  | nil => simp [Rat.mul_zero]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

private theorem sum_mul (ls : List α) (a : Rat) (f : α → Rat) :
    (ls.map fun t => f t * a).sum = (ls.map f).sum * a := by
  simpa only [Rat.mul_comm] using sum_scale ls a f

private theorem sum_perm (f : α → Rat) {ls rs : List α} (perm : ls.Perm rs) :
    (ls.map f).sum = (rs.map f).sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y rest => simp only [List.map_cons,List.sum_cons]; ac_rfl
  | trans _ _ left right => exact left.trans right

private theorem sum_swap (ls : List α) (rs : List β) (f : α → β → Rat) :
    (ls.map fun s => (rs.map (f s)).sum).sum = (rs.map fun t => (ls.map fun s => f s t).sum).sum := by
  induction ls with
  | nil =>
    change 0 = (rs.map fun _ => (0 : Rat)).sum
    induction rs with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons,List.sum_cons,Rat.zero_add,← ih]
  | cons s ls ih => simp only [List.map_cons,List.sum_cons,ih,sum_add]

private def readMirror (z : Cochain (State (mirrorWord w))) (s : State w) : Rat :=
  (orientationGauge s.1.bits : Rat) * z (unreducedMirrorState s)

private def dualMirror (a : Cochain (State w)) (t : State (mirrorWord w)) : Rat :=
  (orientationGauge (unreducedUnmirrorState t).1.bits : Rat) * a (unreducedUnmirrorState t)

private theorem gauge_square (bits : Fin m → Bool) :
    (orientationGauge bits : Rat) * (orientationGauge bits : Rat) = 1 := by
  simpa only [Rat.intCast_mul,Rat.intCast_one] using
    congrArg (fun x : Int => (x : Rat)) (orientationGauge_unit bits)

private theorem readMirror_dualMirror (a : Cochain (State w)) : readMirror (dualMirror a) = a := by
  funext s
  simp only [readMirror,dualMirror,unreducedUnmirror_mirror,← Rat.mul_assoc,gauge_square,Rat.one_mul]

private theorem readMirror_injective : Function.Injective (readMirror (w := w)) := by
  intro u v same
  funext t
  have eq := congrFun same (unreducedUnmirrorState t)
  have read := congrArg (fun x : Rat => (orientationGauge (unreducedUnmirrorState t).1.bits : Rat) * x) eq
  simpa only [readMirror,unreducedMirror_unmirror,← Rat.mul_assoc,gauge_square,Rat.one_mul] using read

/-- The trace pairs complementary colorings of the unreduced rational cubes. -/
def rationalUnreducedMirrorPair (v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) : Rat :=
  ((states w).map fun s => v s * readMirror z s).sum

private def evaluateLeft (z : Cochain (State (mirrorWord w))) : Linear (State w) Unit where
  map v _ := rationalUnreducedMirrorPair v z
  map_add u v := by funext _; simp only [rationalUnreducedMirrorPair,add,Rat.add_mul,sum_add]
  map_scale a v := by funext _; simp only [rationalUnreducedMirrorPair,scale,Rat.mul_assoc,sum_scale]

private def evaluateRight (v : Cochain (State w)) : Linear (State (mirrorWord w)) Unit where
  map z _ := rationalUnreducedMirrorPair v z
  map_add u z := by funext _; simp only [rationalUnreducedMirrorPair,readMirror,add,Rat.mul_add,sum_add]
  map_scale a z := by
    funext _
    simp only [rationalUnreducedMirrorPair,scale]
    rw [← sum_scale]
    apply congrArg List.sum
    exact List.map_congr_left (fun s _ => by simp only [readMirror,scale,mul_left_comm])

theorem rationalUnreducedMirrorPair_differential (v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) :
    rationalUnreducedMirrorPair (rationalDifferential v) z =
      rationalUnreducedMirrorPair v (rationalDifferential z) := by
  simp only [rationalUnreducedMirrorPair,readMirror,rationalDifferential,← sum_mul,← sum_scale]
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← sum_perm _ (unreducedMirrorStates_perm w)]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have entry := congrArg (fun x : Int => (x : Rat)) (signedUnreduced_matrix_transpose s t)
  simp only [Rat.intCast_mul] at entry
  calc
    v s * (signedCoefficient s t : Rat) * ((orientationGauge t.1.bits : Rat) * z (unreducedMirrorState t)) =
      v s * ((orientationGauge t.1.bits : Rat) * (signedCoefficient s t : Rat)) * z (unreducedMirrorState t) := by
        simp only [Rat.mul_assoc,mul_left_comm,Rat.mul_comm]
    _ = _ := by rw [entry]; simp only [mul_left_comm,Rat.mul_comm]

private theorem pair_dualMirror (v a : Cochain (State w)) :
    rationalUnreducedMirrorPair v (dualMirror a) = ((states w).map fun s => v s * a s).sum := by
  rw [rationalUnreducedMirrorPair,readMirror_dualMirror]

private theorem pair_detect_right {z : Cochain (State (mirrorWord w))}
    (annihilates : ∀ v, rationalUnreducedMirrorPair v z = 0) : z = zero := by
  apply readMirror_injective
  funext s
  let eval : Linear (State w) Unit := {
    map v _ := v s
    map_add _ _ := rfl
    map_scale _ _ := rfl }
  have read := congrFun (eval.by_columns (states w) mem_states (states_nodup w) (readMirror z)) ()
  change readMirror z s = ((states w).map fun t => readMirror z t * basisVector t s).sum at read
  have basisSymm (t : State w) : basisVector t s = basisVector s t := by simp [basisVector,eq_comm]
  rw [read,show readMirror (zero : Cochain (State (mirrorWord w))) s = 0 from Rat.mul_zero _]
  simpa only [rationalUnreducedMirrorPair,basisSymm,Rat.mul_comm] using annihilates (basisVector s)

private theorem exists_dual_cycle (z : (unreducedComplex w).Cycle)
    (nonzero : (unreducedComplex w).classOf z ≠ (unreducedComplex w).zeroClass) :
    ∃ y : (unreducedComplex (mirrorWord w)).Cycle, rationalUnreducedMirrorPair z.val y.val ≠ 0 := by
  let d := rationalLinear w
  obtain ⟨c,_⟩ := RationalFiltration.exists_graded_contraction (states w) mem_states (states_nodup w)
    UnreducedCube.quantumDegree d UnreducedCube.rationalDifferential_square (UnreducedCube.rationalLinear_graded w)
  have h : c.project z.val ≠ zero := by
    intro projected
    apply nonzero
    apply ((unreducedComplex w).classOf_eq_zero_iff z).mpr
    refine ⟨c.homotopy z.val,?_⟩
    change d (c.homotopy z.val) = z.val
    have same := c.identity z.val
    rw [show d z.val = zero from z.property, projected, c.homotopy.map_zero] at same
    simpa only [RationalFiltration.add_zero] using same
  obtain ⟨s,hs⟩ : ∃ s, c.project z.val s ≠ 0 := by
    apply Classical.byContradiction
    intro none
    apply h
    funext s
    exact Classical.byContradiction (fun atS => none ⟨s,atS⟩)
  let eval : Linear (State w) Unit := ⟨fun v _ => c.project v s,
    fun u v => congrArg (fun f _ => f s) (c.project.map_add u v),
    fun a v => congrArg (fun f _ => f s) (c.project.map_scale a v)⟩
  let a := fun t => eval (basisVector t) ()
  let y := dualMirror a
  have pairs (v : Cochain (State w)) : rationalUnreducedMirrorPair v y = eval v () := by
    rw [pair_dualMirror]
    exact (congrFun (eval.by_columns (states w) mem_states (states_nodup w) v) ()).symm
  have cycle : rationalDifferential y = zero := by
    apply pair_detect_right
    intro v
    rw [← rationalUnreducedMirrorPair_differential,pairs]
    exact congrFun (c.boundary v) s
  exact ⟨⟨y,cycle⟩,fun eq => hs ((pairs z.val).symm.trans eq)⟩

private theorem eq_of_sub_eq_zero {a b : Rat} (h : a - b = 0) : a = b :=
  Rat.sub_add_cancel.symm.trans (by rw [h,Rat.zero_add])

/-- The unreduced rational pairing descends through the boundary relation. -/
def rationalUnreducedMirrorHomologyPair (x : (unreducedComplex w).Homology)
    (y : (unreducedComplex (mirrorWord w)).Homology) : Rat :=
  Quotient.liftOn₂ x y (fun u v => rationalUnreducedMirrorPair u.val v.val) (by
    rintro u v u' v' ⟨a,ha⟩ ⟨b,hb⟩
    have scaleOne {α : Type} (x : Cochain α) : scale 1 x = x := funext (fun t => Rat.one_mul (x t))
    change rationalDifferential a = sub u.val (scale 1 u'.val) at ha
    change rationalDifferential b = sub v.val (scale 1 v'.val) at hb
    have leftDiff := ha.trans (congrArg (sub u.val) (scaleOne u'.val))
    have rightDiff := hb.trans (congrArg (sub v.val) (scaleOne v'.val))
    calc
      rationalUnreducedMirrorPair u.val v.val = rationalUnreducedMirrorPair u'.val v.val := by
        apply eq_of_sub_eq_zero
        have boundary : rationalUnreducedMirrorPair (rationalDifferential a) v.val = 0 := by
          exact (rationalUnreducedMirrorPair_differential a v.val).trans
            ((congrArg (rationalUnreducedMirrorPair a) v.property).trans
              (congrFun (evaluateRight a).map_zero ()))
        let eval := evaluateLeft v.val
        exact (congrFun (eval.map_sub u.val u'.val) ()).symm.trans
          ((congrArg (fun t => eval t ()) leftDiff).symm.trans boundary)
      _ = rationalUnreducedMirrorPair u'.val v'.val := by
        apply eq_of_sub_eq_zero
        have boundary : rationalUnreducedMirrorPair u'.val (rationalDifferential b) = 0 := by
          exact (rationalUnreducedMirrorPair_differential u'.val b).symm.trans
            ((congrArg (fun t => rationalUnreducedMirrorPair t b) u'.property).trans
              (congrFun (evaluateLeft b).map_zero ()))
        let eval := evaluateRight u'.val
        exact (congrFun (eval.map_sub v.val v'.val) ()).symm.trans
          ((congrArg (fun t => eval t ()) rightDiff).symm.trans boundary))

private theorem homologyPair_combine_left (x x' : (unreducedComplex w).Homology) (a : Rat)
    (y : (unreducedComplex (mirrorWord w)).Homology) :
    rationalUnreducedMirrorHomologyPair ((unreducedComplex w).combineClasses x a x') y =
      rationalUnreducedMirrorHomologyPair x y - a * rationalUnreducedMirrorHomologyPair x' y := by
  refine Quotient.inductionOn₂ x x' (fun u v => Quotient.inductionOn y (fun z => ?_))
  let eval := evaluateLeft z.val
  exact (congrFun (eval.map_sub u.val (scale a v.val)) ()).trans
    (congrArg (fun t : Cochain Unit => eval u.val () - t ()) (eval.map_scale a v.val))

private theorem homologyPair_combine_right (x : (unreducedComplex w).Homology) (a : Rat)
    (y y' : (unreducedComplex (mirrorWord w)).Homology) :
    rationalUnreducedMirrorHomologyPair x ((unreducedComplex (mirrorWord w)).combineClasses y a y') =
      rationalUnreducedMirrorHomologyPair x y - a * rationalUnreducedMirrorHomologyPair x y' := by
  refine Quotient.inductionOn₂ y y' (fun u v => Quotient.inductionOn x (fun z => ?_))
  let eval := evaluateRight z.val
  exact (congrFun (eval.map_sub u.val (scale a v.val)) ()).trans
    (congrArg (fun t : Cochain Unit => eval u.val () - t ()) (eval.map_scale a v.val))

theorem rationalUnreducedMirrorHomologyPair_detect {x : (unreducedComplex w).Homology}
    (nonzero : x ≠ (unreducedComplex w).zeroClass) :
    ∃ y, rationalUnreducedMirrorHomologyPair x y ≠ 0 := by
  revert nonzero
  refine Quotient.inductionOn x (fun z h => ?_)
  obtain ⟨y,detects⟩ := exists_dual_cycle z h
  exact ⟨(unreducedComplex (mirrorWord w)).classOf y,detects⟩

private theorem rank_le_mirror_rank (w : BraidWord n) {k l : Nat}
    (source : (unreducedComplex w).HasRank k)
    (target : (unreducedComplex (mirrorWord w)).HasRank l) : k ≤ l := by
  obtain ⟨r⟩ := source
  obtain ⟨rd⟩ := target
  let C := unreducedComplex w
  let D := unreducedComplex (mirrorWord w)
  obtain ⟨cycles,reads⟩ := rd.exists_cycle_lifts
  let f (v : Fin k → Rat) (j : Fin l) :=
    rationalUnreducedMirrorHomologyPair (r.write v) (D.classOf (cycles j))
  have compatible (u : Fin k → Rat) (a : Rat) (v : Fin k → Rat) :
      f (sub u (scale a v)) = sub (f u) (scale a (f v)) := by
    funext j
    unfold f
    rw [show sub u (scale a v) = (fun i => u i - a * v i) from rfl, r.write_combine, homologyPair_combine_left]
    rfl
  apply (Linear.ofSubScaled f compatible).fin_le_of_injective
  intro u v same
  change f u = f v at same
  let diff := C.combineClasses (r.write u) 1 (r.write v)
  have column (j : Fin l) : rationalUnreducedMirrorHomologyPair diff (D.classOf (cycles j)) = 0 := by
    unfold diff
    rw [homologyPair_combine_left]
    change f u j - 1 * f v j = 0
    rw [congrFun same j,Rat.one_mul,Rat.sub_self]
  have vanishes (h : D.Homology) : rationalUnreducedMirrorHomologyPair diff h = 0 := by
    let representative := D.weightedCycles cycles (rd.read h) (List.finRange l)
    have sameClass : D.classOf representative = h := rd.injective (rd.read_weightedCycles_lifts reads _)
    let eval (x : D.Homology) (_ : Fin l) := rationalUnreducedMirrorHomologyPair diff x
    have linear (x : D.Homology) (a : Rat) (y : D.Homology) (j : Fin l) :
        eval (D.combineClasses x a y) j = eval x j - a * eval y j :=
      homologyPair_combine_right diff a x y
    cases l with
    | zero =>
      rw [← sameClass]
      change rationalUnreducedMirrorHomologyPair diff D.zeroClass = 0
      have atZero := homologyPair_combine_right diff 1 D.zeroClass D.zeroClass
      have combined : (unreducedComplex (mirrorWord w)).combineClasses D.zeroClass 1 D.zeroClass =
          D.zeroClass := D.combineClasses_zero 1
      simpa only [combined,Rat.one_mul,Rat.sub_self] using atZero
    | succ l =>
      have expanded := D.weightedCycles_read cycles eval linear (rd.read h) (List.finRange (l+1)) 0
      change rationalUnreducedMirrorHomologyPair diff (D.classOf representative) =
        ((List.finRange (l+1)).map fun j => rd.read h j * rationalUnreducedMirrorHomologyPair diff (D.classOf (cycles j))).sum at expanded
      rw [sameClass] at expanded
      exact expanded.trans (RationalFiltration.sum_rat_eq_zero_of_terms _ _ (fun j _ => by rw [column,Rat.mul_zero]))
  have trivial : diff = C.zeroClass := by
    apply Classical.byContradiction
    intro nonzero
    obtain ⟨h,pair⟩ := rationalUnreducedMirrorHomologyPair_detect nonzero
    exact pair (vanishes h)
  have equal := (C.class_sub_eq_zero_iff _ _).mp trivial
  rw [← r.read_write u, ← r.read_write v, equal]

/-- For a knot, the unreduced rational rank is unchanged by mirroring. -/
theorem unreduced_mirror_hasRank (b : Braid) (knot : IsKnot b) (k : Nat) :
    (unreducedComplex b.word).HasRank k ↔ (unreducedComplex (mirror b).word).HasRank k := by
  have monotone (a : Braid) {r s : Nat} (h : (unreducedComplex a.word).HasRank r)
      (g : (unreducedComplex (mirror a).word).HasRank s) : r = s := by
    apply Nat.le_antisymm (rank_le_mirror_rank a.word h g)
    have reversed : (unreducedComplex (mirror (mirror a)).word).HasRank r := by rwa [mirror_twice]
    exact rank_le_mirror_rank (mirror a).word g reversed
  have someRank (a : Braid) (knotA : IsKnot a) : ∃ r, (unreducedComplex a.word).HasRank r := by
    obtain ⟨_,_,_,⟨coords⟩⟩ := RationalBarNatan.exists_cyclicHomologyComparison_of_knot a knotA
    exact ⟨_,coords.unreducedCoordinates⟩
  constructor
  · intro original
    obtain ⟨r,rank⟩ := someRank (mirror b) ((mirror_knot b).mpr knot)
    exact (monotone b original rank).symm ▸ rank
  · intro reflected
    obtain ⟨r,rank⟩ := someRank b knot
    exact monotone b rank reflected ▸ rank

end Jones.Khovanov.MirrorCube
