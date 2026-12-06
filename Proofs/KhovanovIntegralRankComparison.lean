import Proofs.KhovanovBocksteinReduced

/-! Compare independent integral and binary families by dividing an
even integral relation by two. -/

namespace Jones.Khovanov.IntegralRank

open Pivot (zero add scale Complex)
open Linearization (sum)
open BasepointSaddle (mul_sum_map sum_map_mul sum_sub_map)
open UnreducedCube (parity parity_mul parity_sum eq_twice_of_parity_false)

variable {α : Type} {k : Nat}

def binaryCombination (family : Fin k → Pivot.Vector α) (coeff : Fin k → Bool) : Pivot.Vector α :=
  fun x => sum (List.finRange k) (fun i => coeff i && family i x)

def integralCombination (family : Fin k → α → Int) (coeff : Fin k → Int) : α → Int :=
  fun x => ((List.finRange k).map fun i => coeff i * family i x).sum

def BinaryIndependent (family : Fin k → Pivot.Vector α) : Prop :=
  ∀ coeff, binaryCombination family coeff = zero → coeff = zero

def IntegralIndependent (family : Fin k → α → Int) : Prop :=
  ∀ coeff, integralCombination family coeff = (fun _ => 0) → coeff = fun _ => 0

theorem parity_integralCombination (family : Fin k → α → Int) (coeff : Fin k → Int) :
    (fun x => parity (integralCombination family coeff x)) =
      binaryCombination (fun i x => parity (family i x)) (fun i => parity (coeff i)) := by
  funext x
  simp only [integralCombination, binaryCombination, parity_sum, parity_mul]

private theorem integralCombination_double (family : Fin k → α → Int) (coeff : Fin k → Int) :
    integralCombination family (fun i => 2 * coeff i) = fun x => 2 * integralCombination family coeff x := by
  funext x
  simp only [integralCombination, mul_sum_map, Int.mul_assoc]

/-- A family whose reductions are independent modulo two has no
nontrivial integral relation. -/
theorem integralIndependent_of_binaryIndependent (family : Fin k → α → Int)
    (independent : BinaryIndependent (fun i x => parity (family i x))) : IntegralIndependent family := by
  intro coeff relation
  funext j
  have descent (size : Nat) (c : Fin k → Int) (bound : (c j).natAbs ≤ size)
      (rel : integralCombination family c = fun _ => 0) : c j = 0 := by
    induction size using Nat.strongRecOn generalizing c with
    | ind size ih =>
      by_cases hj : c j = 0
      · exact hj
      · have even : (fun i => parity (c i)) = zero := by
          apply independent
          rw [← parity_integralCombination, rel]
          rfl
        let half : Fin k → Int := fun i => c i / 2
        have doubled : c = fun i => 2 * half i :=
          funext (fun i => eq_twice_of_parity_false (congrFun even i))
        have halfRelation : integralCombination family half = fun _ => 0 := by
          have h : (fun x => 2 * integralCombination family half x) = fun _ => 0 := by
            simpa only [integralCombination_double] using Eq.mp (congrArg (fun c =>
              integralCombination family c = (fun _ => 0)) doubled) rel
          funext x
          have atX := congrFun h x
          omega
        have atJ : c j = 2 * half j := congrFun doubled j
        have halfNonzero : half j ≠ 0 := fun h => hj (by simp [atJ, h])
        have absEq := congrArg Int.natAbs atJ
        rw [Int.natAbs_mul] at absEq
        have halfPositive : 0 < (half j).natAbs := Int.natAbs_pos.mpr halfNonzero
        change (c j).natAbs = 2 * (half j).natAbs at absEq
        have smaller : (half j).natAbs < size := by omega
        have halfZero := ih (half j).natAbs smaller half (Nat.le_refl _) halfRelation
        exact (halfNonzero halfZero).elim
  exact descent (coeff j).natAbs coeff (Nat.le_refl _) relation

private theorem binaryCombination_cons (v : Pivot.Vector α) (family : Fin k → Pivot.Vector α)
    (coeff : Fin (k+1) → Bool) :
    binaryCombination (Fin.cases v family) coeff =
      add (scale (coeff 0) v) (binaryCombination family (fun i => coeff i.succ)) := by
  funext x
  simp [binaryCombination, List.finRange_succ, Linearization.sum_map_eq, add, scale]

theorem integralCombination_cons (v : α → Int) (family : Fin k → α → Int)
    (coeff : Fin (k+1) → Int) (x : α) :
    integralCombination (Fin.cases v family) coeff x =
      coeff 0 * v x + integralCombination family (fun i => coeff i.succ) x := by
  simp [integralCombination, List.finRange_succ, List.map_map, Function.comp_def]

theorem binaryIndependent_cons {v : Pivot.Vector α} {family : Fin k → Pivot.Vector α}
    (independent : BinaryIndependent family) (outside : ∀ c, binaryCombination family c ≠ v) :
    BinaryIndependent (Fin.cases v family) := by
  intro coeff rel
  rw [binaryCombination_cons] at rel
  cases h : coeff 0 with
  | false =>
    have tail : binaryCombination family (fun i => coeff i.succ) = zero := by simpa [h] using rel
    have zeros := independent _ tail
    funext j
    exact Fin.cases h (fun i => congrFun zeros i) j
  | true =>
    have opposite : add v (binaryCombination family (fun i => coeff i.succ)) = zero := by simpa [h] using rel
    have cancel := congrArg (add v) opposite
    have equal : binaryCombination family (fun i => coeff i.succ) = v := by
      simpa only [← Pivot.add_assoc, Pivot.add_self, Pivot.zero_add, Pivot.add_zero] using cancel
    exact (outside _ equal).elim

theorem integralIndependent_double_first {v : α → Int} {family : Fin k → α → Int}
    (independent : IntegralIndependent (Fin.cases v family)) :
    IntegralIndependent (Fin.cases (fun x => 2 * v x) family) := by
  intro coeff relation
  let twice : Fin (k+1) → Int := Fin.cases (2 * coeff 0) (fun i => coeff i.succ)
  have rel : integralCombination (Fin.cases v family) twice = fun _ => 0 := by
    funext x
    have atX := congrFun relation x
    rw [integralCombination_cons] at atX ⊢
    simpa only [twice, Fin.cases_zero, Fin.cases_succ, Int.mul_assoc, Int.mul_left_comm 2 (coeff 0)] using atX
  have allZero := independent twice rel
  funext i
  refine Fin.cases ?_ (fun j => congrFun allZero j.succ) i
  have atZero := congrFun allZero 0
  change 2 * coeff 0 = 0 at atZero
  change coeff 0 = 0
  omega

theorem binaryCombination_map {β : Type} (f : Pivot.Vector α → Pivot.Vector β)
    (mapZero : f zero = zero) (mapAdd : ∀ u v, f (add u v) = add (f u) (f v))
    (family : Fin k → Pivot.Vector α) (coeff : Fin k → Bool) :
    binaryCombination (fun i => f (family i)) coeff = f (binaryCombination family coeff) := by
  have mapScale (a : Bool) (v : Pivot.Vector α) : f (scale a v) = scale a (f v) := by
    cases a <;> simp [mapZero]
  have commute (ports : List (Fin k)) : (fun x => sum ports (fun i => coeff i && f (family i) x)) =
      f (fun x => sum ports (fun i => coeff i && family i x)) := by
    induction ports with
    | nil => exact mapZero.symm
    | cons i rest ih =>
      change add (scale (coeff i) (f (family i))) (fun x => sum rest (fun i => coeff i && f (family i) x)) = _
      rw [ih, ← mapScale, ← mapAdd]
      rfl
  exact commute _

theorem binaryCombination_boundary (d : Complex α) (family : Fin k → Pivot.Vector α) (coeff : Fin k → Bool) :
    binaryCombination (fun i => d.d (family i)) coeff = d.d (binaryCombination family coeff) :=
  binaryCombination_map d.d d.map_zero d.map_add family coeff

theorem binaryIndependent_of_injective_map {β : Type} {family : Fin k → Pivot.Vector α}
    (f : Pivot.Vector α → Pivot.Vector β) (mapZero : f zero = zero)
    (mapAdd : ∀ u v, f (add u v) = add (f u) (f v)) (injective : Function.Injective f)
    (independent : BinaryIndependent family) : BinaryIndependent (fun i => f (family i)) := by
  intro coeff rel
  rw [binaryCombination_map f mapZero mapAdd, ← mapZero] at rel
  exact independent coeff (injective rel)

private theorem sum_zero_map (l : List ι) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l <;> simp_all

theorem integralCombination_zero (family : Fin k → α → Int) :
    integralCombination family (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [integralCombination, sum_zero_map]

private theorem head_nonzero {family : Fin (k+1) → α → Int} (independent : IntegralIndependent family) :
    ∃ x, family 0 x ≠ 0 := by
  apply Classical.byContradiction
  intro noCoordinate
  let coeff : Fin (k+1) → Int := Fin.cases 1 (fun _ => 0)
  have familyEq : family = Fin.cases (family 0) (fun i => family i.succ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have relation : integralCombination family coeff = fun _ => 0 := by
    funext x
    have atX : family 0 x = 0 := Classical.byContradiction (fun h => noCoordinate ⟨x, h⟩)
    have tail : (fun i : Fin k => coeff i.succ) = fun _ => 0 := rfl
    rw [familyEq, integralCombination_cons, tail, integralCombination_zero]
    simpa [coeff] using atX
  exact (by decide : (1 : Int) ≠ 0) (congrFun (independent coeff relation) 0)

private theorem independent_eliminate_head (family : Fin (k+1) → α → Int) (pivot : α)
    (independent : IntegralIndependent family) (nonzero : family 0 pivot ≠ 0) :
    IntegralIndependent (fun i x => family 0 pivot * family i.succ x - family i.succ pivot * family 0 x) := by
  intro coeff rel
  let tail : Fin k → α → Int := fun i => family i.succ
  let v := family 0
  let p := v pivot
  let a := integralCombination tail coeff pivot
  let lifted : Fin (k+1) → Int := Fin.cases (-a) (fun i => p * coeff i)
  have familyEq : family = Fin.cases v tail := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have eliminate (x : α) :
      integralCombination (fun i x => p * tail i x - tail i pivot * v x) coeff x =
        p * integralCombination tail coeff x - a * v x := by
    dsimp only [a, integralCombination]
    rw [mul_sum_map, sum_map_mul, ← sum_sub_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Int.mul_sub, Int.mul_left_comm (coeff i) p, Int.mul_assoc (coeff i)]
  have liftedRelation : integralCombination family lifted = fun _ => 0 := by
    funext x
    have hz := congrFun rel x
    change integralCombination (fun i x => p * tail i x - tail i pivot * v x) coeff x = 0 at hz
    rw [eliminate] at hz
    rw [familyEq, integralCombination_cons]
    change (-a) * v x + integralCombination tail (fun i => p * coeff i) x = 0
    have factor : integralCombination tail (fun i => p * coeff i) x = p * integralCombination tail coeff x := by
      simp only [integralCombination, mul_sum_map, Int.mul_assoc]
    rw [factor, Int.neg_mul]
    omega
  have allZero := independent lifted liftedRelation
  funext i
  have atI := congrFun allZero i.succ
  change p * coeff i = 0 at atI
  exact (Int.mul_eq_zero.mp atI).resolve_left nonzero

/-- A family supported on a finite list of coordinates has at most as
many independent integer vectors as coordinates. -/
theorem integralIndependent_length_le [DecidableEq α] (coordinates : List α) (family : Fin k → α → Int)
    (supported : ∀ i x, x ∉ coordinates → family i x = 0) (independent : IntegralIndependent family) :
    k ≤ coordinates.length := by
  have bound (size : Nat) : ∀ (l : List α), l.length ≤ size → ∀ {m} (f : Fin m → α → Int),
      (∀ i x, x ∉ l → f i x = 0) → IntegralIndependent f → m ≤ l.length := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro l len m f support indep
      cases m with
      | zero => exact Nat.zero_le _
      | succ m =>
        obtain ⟨pivot, nonzero⟩ := head_nonzero indep
        have mem : pivot ∈ l := Classical.byContradiction (fun h => nonzero (support 0 pivot h))
        let rest := l.erase pivot
        have restLength : rest.length = l.length - 1 := List.length_erase_of_mem mem
        have positive : 0 < l.length := List.length_pos_of_mem mem
        have smaller : rest.length < size := by omega
        let tail : Fin m → α → Int := fun i x => f 0 pivot * f i.succ x - f i.succ pivot * f 0 x
        have tailSupport (i : Fin m) (x : α) (hx : x ∉ rest) : tail i x = 0 := by
          by_cases eq : x = pivot
          · subst x
            simp [tail, Int.mul_comm]
          · have outside : x ∉ l := fun h => hx ((List.mem_erase_of_ne eq).mpr h)
            simp [tail, support i.succ x outside, support 0 x outside]
        have tailBound := ih rest.length smaller rest (Nat.le_refl _) tail tailSupport
          (independent_eliminate_head f pivot indep nonzero)
        omega
  exact bound coordinates.length coordinates (Nat.le_refl _) family supported independent

end Jones.Khovanov.IntegralRank

namespace Jones.Khovanov.UnreducedCube

open Pivot (zero add)
open IntegralRank

variable {n : Nat} {word : BraidWord n}

private theorem nonboundary_half_of_bockstein (h : (complex word).Homology)
    (nonzero : bockstein word h ≠ (complex word).zeroClass) :
    ∃ z : State word → Int, (complex word).d (modTwo z) = zero ∧
      ∀ w, (complex word).d w ≠ modTwo (fun t => signedDifferential z t / 2) := by
  revert nonzero
  refine Quotient.inductionOn h ?_
  intro u nonzero
  let z := binaryLift u.val
  have reduction : modTwo z = u.val := modTwo_binaryLift u.val
  have cycle : (complex word).d (modTwo z) = zero := reduction ▸ u.property
  have asLift : u = ⟨modTwo z, cycle⟩ := Subtype.ext reduction.symm
  refine ⟨z, cycle, fun w boundary => nonzero ?_⟩
  rw [asLift, bockstein_of_lift]
  apply Quotient.sound
  refine ⟨w, ?_⟩
  change (complex word).d w = add (modTwo (fun t => signedDifferential z t / 2)) zero
  rw [Pivot.add_zero, boundary]

/-- A nonzero Bockstein gives one more independent integral boundary
than any chosen independent family of mod-two boundaries. -/
theorem integral_boundary_growth_of_bockstein {k : Nat} (preimages : Fin k → Pivot.Vector (State word))
    (independent : BinaryIndependent (fun i => (complex word).d (preimages i)))
    (h : (complex word).Homology) (nonzero : bockstein word h ≠ (complex word).zeroClass) :
    ∃ lifts : Fin (k+1) → State word → Int,
      IntegralIndependent (fun i => signedDifferential (lifts i)) := by
  obtain ⟨z, closed, outside⟩ := nonboundary_half_of_bockstein h nonzero
  let half : State word → Int := fun t => signedDifferential z t / 2
  let integralFamily (i : Fin k) := signedDifferential (binaryLift (preimages i))
  have reduceFamily (i : Fin k) : modTwo (integralFamily i) = (complex word).d (preimages i) := by
    change modTwo (signedDifferential (binaryLift (preimages i))) = _
    rw [modTwo_signedDifferential, modTwo_binaryLift]
  have binaryExtend : BinaryIndependent (Fin.cases (modTwo half) (fun i => (complex word).d (preimages i))) :=
    binaryIndependent_cons independent (fun c equal => outside (binaryCombination preimages c)
      ((binaryCombination_boundary _ preimages c).symm.trans equal))
  have reduceExtended : (fun i => modTwo (Fin.cases half integralFamily i)) =
      Fin.cases (modTwo half) (fun i => (complex word).d (preimages i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact reduceFamily j
  have signedExtended : IntegralIndependent (Fin.cases half integralFamily) :=
    integralIndependent_of_binaryIndependent _ (by
      change BinaryIndependent (fun i => modTwo (Fin.cases half integralFamily i))
      rwa [reduceExtended])
  refine ⟨Fin.cases z (fun i => binaryLift (preimages i)), ?_⟩
  have familyEq : (fun i => signedDifferential (Fin.cases z (fun i => binaryLift (preimages i)) i)) =
      Fin.cases (fun t => 2 * half t) integralFamily := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact signedDifferential_eq_twice_of_cycle z closed
    · rfl
  rw [familyEq]
  exact integralIndependent_double_first signedExtended

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.Reduction

open IntegralRank

/-- The packed first-differential checker certifies strict growth of
the boundary rank from F₂ to the integral lattice. -/
theorem integral_boundary_growth_of_checkFirstDifferential (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    {k : Nat} (preimages : Fin k → Pivot.Vector (UnreducedCube.State b.word))
    (independent : BinaryIndependent (fun i => (UnreducedCube.complex b.word).d (preimages i))) :
    ∃ lifts : Fin (k+1) → UnreducedCube.State b.word → Int,
      IntegralIndependent (fun i => UnreducedCube.signedDifferential (lifts i)) := by
  obtain ⟨h, nonzero⟩ := unreduced_bockstein_nonzero_of_checkFirstDifferential b degree source target dual accepted
  exact UnreducedCube.integral_boundary_growth_of_bockstein preimages independent h nonzero

end Jones.Khovanov.Reduction
