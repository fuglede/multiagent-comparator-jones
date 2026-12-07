import Proofs.KhovanovMirrorTraceInverse

/-! Extend the verified filtered trace pairing from integers to the
rational Bar–Natan specialization. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube
open RationalBarNatan (rationalize integralSpecialization rationalize_integralSpecialization specializedDifferential)
open RationalFiltration (Linear Cochain add scale zero basisVector)
open IntegralRank (sum_intCast clear_denominators)

variable {n : Nat} {w : BraidWord n}

private theorem sum_scale (ls : List α) (c : Rat) (f : α → Rat) :
    (ls.map fun t => c * f t).sum = c * (ls.map f).sum := by
  induction ls with
  | nil => simp [Rat.mul_zero]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

private theorem sum_add (ls : List α) (f g : α → Rat) :
    (ls.map fun t => f t + g t).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => simp [Rat.zero_add]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ac_rfl

private theorem sum_sub (ls : List α) (f g : α → Rat) :
    (ls.map fun t => f t - g t).sum = (ls.map f).sum - (ls.map g).sum := by
  simp only [Rat.sub_eq_add_neg, sum_add]
  have negSum (xs : List α) : (xs.map fun x => -g x).sum = -(xs.map g).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.neg_add]
  rw [negSum]

private theorem sum_scale_inside (ls : List α) (c : Rat) (f g : α → Rat) :
    (ls.map fun x => f x * (c * g x)).sum = c * (ls.map fun x => f x * g x).sum := by
  rw [← sum_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [← Rat.mul_assoc, Rat.mul_comm (f x) c, Rat.mul_assoc]

private theorem scale_injective {α : Type} {a : Rat} (nonzero : a ≠ 0) :
    Function.Injective (scale (α := α) a) := by
  intro u v same
  funext t
  have eq := congrFun same t
  change a * u t = a * v t at eq
  have difference : a * (u t - v t) = 0 := by rw [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,eq,Rat.add_neg_cancel]
  have zero := (Rat.mul_eq_zero.mp difference).resolve_left nonzero
  simpa only [Rat.sub_add_cancel,Rat.zero_add] using congrArg (· + v t) zero

private noncomputable def traceReadRat : Linear (State (mirrorWord w)) (State w) where
  map z s := ((states w).map fun t => (signedTraceMatrix s t : Rat) * z (mirrorState t)).sum
  map_add u v := by
    funext s
    simp only [add,Rat.mul_add,sum_add]
  map_scale c v := by
    funext s
    simp only [scale,sum_scale_inside]

private noncomputable def traceDualRat : Linear (State w) (State (mirrorWord w)) where
  map a t := ((states w).map fun s => (signedInverseTraceMatrix (unmirrorState t) s : Rat) * a s).sum
  map_add u v := by
    funext t
    simp only [add,Rat.mul_add,sum_add]
  map_scale c v := by
    funext t
    simp only [scale,sum_scale_inside]

private theorem rationalize_traceRead (z : State (mirrorWord w) → Int) :
    rationalize (traceRead z) = traceReadRat (rationalize z) := by
  funext s
  simp only [rationalize,traceRead,traceReadRat,sum_intCast,Rat.intCast_mul]

private theorem rationalize_traceDual (a : State w → Int) :
    rationalize (signedTraceDual a) = traceDualRat (rationalize a) := by
  funext t
  simp only [rationalize,signedTraceDual,traceDualRat,sum_intCast,Rat.intCast_mul]

private theorem read_dual (a : Cochain (State w)) : traceReadRat (traceDualRat a) = a := by
  obtain ⟨c,nonzero,u,hu⟩ := clear_denominators (states w) mem_states a
  change rationalize u = scale c a at hu
  apply scale_injective nonzero
  rw [← traceReadRat.map_scale, ← traceDualRat.map_scale, ← hu,
    ← rationalize_traceDual, ← rationalize_traceRead, traceRead_signedTraceDual]

private theorem dual_read (z : Cochain (State (mirrorWord w))) : traceDualRat (traceReadRat z) = z := by
  obtain ⟨c,nonzero,u,hu⟩ := clear_denominators (states (mirrorWord w)) mem_states z
  change rationalize u = scale c z at hu
  apply scale_injective nonzero
  rw [← traceDualRat.map_scale, ← traceReadRat.map_scale, ← hu,
    ← rationalize_traceRead, ← rationalize_traceDual, signedTraceDual_traceRead]

/-- The rational extension of the inverse trace form on a coordinate functional. -/
noncomputable def rationalTraceDual (a : Cochain (State w)) : Cochain (State (mirrorWord w)) := traceDualRat a

/-- Pair rational cochains on a braid and its mirror. -/
noncomputable def rationalMirrorPair (v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) : Rat :=
  ((states w).map fun s => v s * traceReadRat z s).sum

theorem rationalMirrorPair_zero_left (z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair (zero : Cochain (State w)) z = 0 := by
  exact RationalFiltration.sum_rat_eq_zero_of_terms _ _ (fun s _ => Rat.zero_mul _)

theorem rationalMirrorPair_zero_right (v : Cochain (State w)) :
    rationalMirrorPair v (zero : Cochain (State (mirrorWord w))) = 0 := by
  rw [rationalMirrorPair,traceReadRat.map_zero]
  exact RationalFiltration.sum_rat_eq_zero_of_terms _ _ (fun s _ => Rat.mul_zero _)

theorem rationalMirrorPair_scale_left (c : Rat) (v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair (scale c v) z = c * rationalMirrorPair v z := by
  simp only [rationalMirrorPair,scale,Rat.mul_assoc,sum_scale]

theorem rationalMirrorPair_scale_right (c : Rat) (v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair v (scale c z) = c * rationalMirrorPair v z := by
  rw [rationalMirrorPair,traceReadRat.map_scale]
  simp only [scale,sum_scale_inside,rationalMirrorPair]

theorem rationalMirrorPair_sub_left (u v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair (RationalFiltration.sub u v) z = rationalMirrorPair u z - rationalMirrorPair v z := by
  have self (a b c : Rat) : (a - b) * c = a * c - b * c := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.sub_eq_add_neg]
  simp only [rationalMirrorPair,RationalFiltration.sub,self,sum_sub]

theorem rationalMirrorPair_sub_right (v : Cochain (State w)) (y z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair v (RationalFiltration.sub y z) = rationalMirrorPair v y - rationalMirrorPair v z := by
  rw [rationalMirrorPair,traceReadRat.map_sub]
  have self (a b c : Rat) : a * (b - c) = a * b - a * c := by
    rw [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,Rat.sub_eq_add_neg]
  simp only [rationalMirrorPair,RationalFiltration.sub,self,sum_sub]

private theorem rationalize_mirrorPair (v : State w → Int) (z : State (mirrorWord w) → Int) :
    (signedDeformedMirrorPair v z : Rat) = rationalMirrorPair (rationalize v) (rationalize z) := by
  rw [signedDeformedMirrorPair_traceRead]
  simp only [rationalMirrorPair,sum_intCast,Rat.intCast_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact congrArg (fun r : Rat => (v s : Rat) * r) (congrFun (rationalize_traceRead z) s)

/-- The rational specialized differentials remain adjoint. -/
theorem rationalMirrorPair_differential (v : Cochain (State w)) (z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair (specializedDifferential w v) z =
      rationalMirrorPair v (specializedDifferential (mirrorWord w) z) := by
  obtain ⟨a,aNonzero,u,uLift⟩ := clear_denominators (states w) mem_states v
  obtain ⟨b,bNonzero,y,yLift⟩ := clear_denominators (states (mirrorWord w)) mem_states z
  change rationalize u = scale a v at uLift
  change rationalize y = scale b z at yLift
  have adjoint := congrArg (fun x : Int => (x : Rat)) (signedDeformedMirrorPair_differential u y)
  rw [rationalize_mirrorPair, rationalize_mirrorPair, rationalize_integralSpecialization,
    rationalize_integralSpecialization, uLift, yLift,
    (specializedDifferential w).map_scale, (specializedDifferential (mirrorWord w)).map_scale,
    rationalMirrorPair_scale_left, rationalMirrorPair_scale_right,
    rationalMirrorPair_scale_left, rationalMirrorPair_scale_right, ← Rat.mul_assoc, ← Rat.mul_assoc] at adjoint
  have nonzero : a * b ≠ 0 := fun eq => (Rat.mul_eq_zero.mp eq).elim aNonzero bNonzero
  have cancellation := scale_injective (α := Unit) nonzero
    (show scale (a * b) (fun _ : Unit => rationalMirrorPair (specializedDifferential w v) z) =
        scale (a * b) (fun _ : Unit => rationalMirrorPair v (specializedDifferential (mirrorWord w) z)) from funext (fun _ => adjoint))
  exact congrFun cancellation ()

theorem rationalMirrorPair_traceDual (v a : Cochain (State w)) :
    rationalMirrorPair v (rationalTraceDual a) = ((states w).map fun s => v s * a s).sum := by
  rw [rationalMirrorPair,rationalTraceDual,read_dual]

private theorem rationalMirrorPair_basis_left (s : State w) (z : Cochain (State (mirrorWord w))) :
    rationalMirrorPair (basisVector s) z = traceReadRat z s := by
  unfold rationalMirrorPair
  have evaluate (basis : List (State w)) (present : s ∈ basis) (nd : basis.Nodup) :
      (basis.map fun t => basisVector s t * traceReadRat z t).sum = traceReadRat z s := by
    induction basis with
    | nil => simp at present
    | cons t ts ih =>
      obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp present with rfl | inTail
      · have empty : (ts.map fun u => basisVector s u * traceReadRat z u).sum = 0 := by
          apply RationalFiltration.sum_rat_eq_zero_of_terms
          intro u member
          have off : u ≠ s := fun same => outside (same ▸ member)
          simp [basisVector,off,Rat.zero_mul]
        rw [List.map_cons,List.sum_cons,empty]
        simp [basisVector,Rat.one_mul,Rat.add_zero]
      · have off : t ≠ s := fun same => outside (same.symm ▸ inTail)
        rw [List.map_cons,List.sum_cons,ih inTail tail]
        simp [basisVector,off,Rat.zero_mul,Rat.zero_add]
  exact evaluate (states w) (mem_states s) (states_nodup w)

theorem rationalMirrorPair_nondegenerate_right {z : Cochain (State (mirrorWord w))}
    (annihilates : ∀ v, rationalMirrorPair v z = 0) : z = zero := by
  have readZero : traceReadRat z = zero := by
    funext s
    exact (rationalMirrorPair_basis_left s z).symm.trans (annihilates (basisVector s))
  rw [← dual_read z,readZero,traceDualRat.map_zero]

/-- Every evaluated linear map on the primal cochains is represented
by a mirror cochain. -/
theorem exists_rationalMirrorPair_precompose (H : Linear (State w)) (z : Cochain (State (mirrorWord w))) :
    ∃ y : Cochain (State (mirrorWord w)), ∀ v, rationalMirrorPair v y = rationalMirrorPair (H v) z := by
  let eval : Linear (State w) Unit := {
    map := fun v _ => rationalMirrorPair (H v) z
    map_add := fun u v => by
      funext t
      change rationalMirrorPair (H (add u v)) z = _
      rw [H.map_add]
      simp only [rationalMirrorPair,add,Rat.add_mul,sum_add]
    map_scale := fun a v => by
      funext t
      change rationalMirrorPair (H (scale a v)) z = a * rationalMirrorPair (H v) z
      rw [H.map_scale,rationalMirrorPair_scale_left] }
  let a (s : State w) := eval (basisVector s) ()
  refine ⟨rationalTraceDual a,fun v => ?_⟩
  rw [rationalMirrorPair_traceDual]
  exact (congrFun (eval.by_columns (states w) mem_states (states_nodup w) v) ()).symm

theorem rationalTraceDual_filtration {q : Int} {a : Cochain (State w)}
    (supported : ∀ s, q < s.bidegree.2 → a s = 0) :
    ∀ t, t.bidegree.2 < -q → rationalTraceDual a t = 0 := by
  intro t below
  change ((states w).map fun s => (signedInverseTraceMatrix (unmirrorState t) s : Rat) * a s).sum = 0
  apply RationalFiltration.sum_rat_eq_zero_of_terms
  intro s _
  by_cases off : signedInverseTraceMatrix (unmirrorState t) s = 0
  · rw [off,Rat.intCast_zero,Rat.zero_mul]
  · have swapped : signedInverseTraceMatrix s (unmirrorState t) ≠ 0 :=
      fun h => off ((signedInverseTraceMatrix_symm _ _).trans h)
    have bound := signedInverseTraceMatrix_quantum _ _ swapped
    rw [mirror_unmirrorState] at bound
    rw [supported s (by omega),Rat.mul_zero]

/-- Annihilating an upper cut forces the complementary upper
filtration on the mirror. -/
theorem rationalMirrorPair_annihilator_above {q : Int} {z : Cochain (State (mirrorWord w))}
    (kills : ∀ v, RationalFiltration.Filtered (fun s => s.bidegree.2) q v → rationalMirrorPair v z = 0) :
    RationalFiltration.Filtered (fun s => s.bidegree.2) (1-q) z := by
  have support (s : State w) (high : q-1 < s.bidegree.2) : traceReadRat z s = 0 := by
    rw [← rationalMirrorPair_basis_left]
    apply kills
    intro t ht
    change t.bidegree.2 < q at ht
    exact ite_eq_right (fun same => by subst t; omega)
  intro t below
  change t.bidegree.2 < 1-q at below
  have dual := rationalTraceDual_filtration (q := q-1) support t (by omega)
  change traceDualRat (traceReadRat z) t = 0 at dual
  rwa [dual_read] at dual

/-- Cochains at strictly positive total filtration pair to zero. -/
theorem rationalMirrorPair_above {q r : Int} {v : Cochain (State w)} {z : Cochain (State (mirrorWord w))}
    (highV : ∀ s, s.bidegree.2 < q → v s = 0)
    (highZ : ∀ t, t.bidegree.2 < r → z t = 0)
    (positive : 0 < q + r) :
    rationalMirrorPair v z = 0 := by
  unfold rationalMirrorPair
  apply RationalFiltration.sum_rat_eq_zero_of_terms
  intro s _
  by_cases low : s.bidegree.2 < q
  · rw [highV s low,Rat.zero_mul]
  · have row : traceReadRat z s = 0 := by
      apply RationalFiltration.sum_rat_eq_zero_of_terms
      intro t _
      by_cases zeroPair : signedTraceMatrix s t = 0
      · rw [zeroPair,Rat.intCast_zero,Rat.zero_mul]
      · have bound := signedTraceMatrix_quantum s t zeroPair
        rw [highZ _ (by omega),Rat.mul_zero]
    rw [row,Rat.mul_zero]

end Jones.Khovanov.MirrorCube
