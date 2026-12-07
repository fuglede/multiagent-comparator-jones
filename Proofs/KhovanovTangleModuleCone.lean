import Proofs.KhovanovTangleModuleRank

/-! Finite coordinates for the homology of multiplication cones in the
cyclic coefficient model of reduced Bar–Natan homology. -/

namespace Jones.Khovanov.TangleModule

variable {m : Nat} {powers : Fin m → Nat}

/-- Multiplication by `H^d` in the free and cyclic summands. -/
def mulHPow (d : Nat) (u : Element powers) : Element powers where
  coeff
    | .inl k => if d ≤ k then u.coeff (.inl (k-d)) else 0
    | .inr (i, k) => if d ≤ k ∧ k < powers i then u.coeff (.inr (i, k-d)) else 0
  freeSupport := by
    obtain ⟨bound, support⟩ := u.freeSupport
    refine ⟨bound + d, fun k hk => ?_⟩
    exact (ite_eq_left (show d ≤ k by omega)).trans (support (k-d) (by omega))
  torsionSupport i k hk := ite_eq_right (fun h => (Nat.not_lt_of_ge hk) h.2)

theorem mulHPow_one (u : Element powers) : mulHPow 1 u = mulH u := by
  ext k
  rcases k with (_ | k) | ⟨i, _ | k⟩
  · rfl
  · simp [mulHPow, mulH]
  · simp [mulHPow, mulH]
  · simp [mulHPow, mulH]

theorem mulHPow_add (a b : Nat) (u : Element powers) : mulHPow (a+b) u = mulHPow a (mulHPow b u) := by
  ext s
  rcases s with k | ⟨i, k⟩
  · simp only [mulHPow]
    by_cases enough : a+b ≤ k
    · simp [enough, show a ≤ k by omega, show b ≤ k-a by omega, show k-(a+b) = k-a-b by omega]
    · by_cases first : a ≤ k
      · simp [enough, first, show ¬ b ≤ k-a by omega]
      · simp [enough, first]
  · simp only [mulHPow]
    by_cases inside : k < powers i
    · by_cases enough : a+b ≤ k
      · simp [inside, enough, show a ≤ k by omega, show b ≤ k-a by omega,
          show k-a < powers i by omega, show k-(a+b) = k-a-b by omega]
      · by_cases first : a ≤ k
        · simp [inside, enough, first, show ¬ b ≤ k-a by omega]
        · simp [inside, enough, first]
    · simp [inside]

theorem mulHPow_two (u : Element powers) : mulHPow 2 u = mulH (mulH u) := by
  rw [show (2 : Nat) = 1+1 from rfl, mulHPow_add, mulHPow_one, mulHPow_one]

private theorem mulHPow_subScaled (d : Nat) (u v : Element powers) (a : Rat) :
    mulHPow d (subScaled u a v) = subScaled (mulHPow d u) a (mulHPow d v) := by
  ext s
  rcases s with k | ⟨i,k⟩
  · by_cases enough : d ≤ k <;> simp [mulHPow, subScaled, enough, Rat.mul_zero, Rat.sub_self]
  · by_cases kept : d ≤ k ∧ k < powers i <;> simp [mulHPow, subScaled, kept, Rat.mul_zero, Rat.sub_self]

private def shiftDown (d : Nat) (v : Element powers) : Element powers where
  coeff
    | .inl k => v.coeff (.inl (k+d))
    | .inr (i, k) => v.coeff (.inr (i, k+d))
  freeSupport := by
    obtain ⟨bound, support⟩ := v.freeSupport
    exact ⟨bound, fun k hk => support (k+d) (by omega)⟩
  torsionSupport i k hk := v.torsionSupport i (k+d) (by omega)

/-- The image of `H^d` consists of vectors with no coefficients below
power `d`. In each cyclic summand only powers below its exponent occur. -/
theorem mem_image_mulHPow (d : Nat) (v : Element powers) : (∃ u, mulHPow d u = v) ↔
    (∀ k : Fin d, v.coeff (.inl k) = 0) ∧
      (∀ i (k : Fin (min d (powers i))), v.coeff (.inr (i, k)) = 0) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun k => ?_, fun i k => ?_⟩
    · exact ite_eq_right (by omega)
    · exact ite_eq_right (by have := k.isLt; omega)
  · rintro ⟨free, torsion⟩
    refine ⟨shiftDown d v, ?_⟩
    ext s
    rcases s with k | ⟨i,k⟩
    · by_cases enough : d ≤ k
      · simp [mulHPow, shiftDown, enough, show k-d+d = k by omega]
      · simpa [mulHPow, enough] using (free ⟨k, by omega⟩).symm
    · by_cases inside : k < powers i
      · by_cases enough : d ≤ k
        · simp [mulHPow, shiftDown, enough, inside, show k-d+d = k by omega]
        · simpa [mulHPow, enough] using (torsion i ⟨k, by omega⟩).symm
      · simp [mulHPow, inside, v.torsionSupport i k (by omega)]

private theorem ker_mulHPow_free {d : Nat} {u : Element powers} (closed : mulHPow d u = 0) (k : Nat) :
    u.coeff (.inl k) = 0 := by
  have atNext := congrArg (fun v : Element powers => v.coeff (.inl (k+d))) closed
  simpa [mulHPow, show d ≤ k+d by omega] using atNext

private theorem ker_mulHPow_below {d : Nat} {u : Element powers} (closed : mulHPow d u = 0)
    (i : Fin m) (k : Nat) (below : k < powers i - d) : u.coeff (.inr (i,k)) = 0 := by
  have atNext := congrArg (fun v : Element powers => v.coeff (.inr (i, k+d))) closed
  simpa [mulHPow, show d ≤ k+d by omega, show k+d < powers i by omega] using atNext

/-- A cone cycle consists of a coefficient vector killed by `H^d`
and an arbitrary vector in the receiving copy. -/
abbrev ConeCycle (powers : Fin m → Nat) (d : Nat) := {u : Element powers // mulHPow d u = 0} × Element powers

abbrev TorsionSlot (powers : Fin m → Nat) (d : Nat) := Σ i : Fin m, Fin (min d (powers i))

/-- Finite coordinates for the kernel and the quotient by the image.
Each cyclic summand contributes to both sides of the cone. -/
inductive ConeSlot (powers : Fin m → Nat) (d : Nat) where
  | free (k : Fin d)
  | kernel (j : TorsionSlot powers d)
  | torsion (j : TorsionSlot powers d)

/-- Read the top coefficients of the kernel vector and the low
coefficients of the receiving vector. -/
def coneCoordinates {d : Nat} (z : ConeCycle powers d) : ConeSlot powers d → Rat
  | .free k => z.2.coeff (.inl k)
  | .kernel ⟨i, k⟩ => z.1.val.coeff (.inr (i, powers i - d + k))
  | .torsion ⟨i, k⟩ => z.2.coeff (.inr (i, k))

private def kernelRepresentative {d : Nat} (data : ConeSlot powers d → Rat) : Element powers where
  coeff
    | .inl _ => 0
    | .inr (i, k) =>
      if h : powers i - d ≤ k ∧ k < powers i then
        data (.kernel ⟨i, ⟨k - (powers i - d), by omega⟩⟩)
      else 0
  freeSupport := ⟨0, fun _ _ => rfl⟩
  torsionSupport i k outside := dite_eq_right (fun h => (Nat.not_lt_of_ge outside) h.2)

private theorem kernelRepresentative_closed {d : Nat} (data : ConeSlot powers d → Rat) :
    mulHPow d (kernelRepresentative data) = 0 := by
  ext s
  rcases s with k | ⟨i,k⟩
  · simp [mulHPow, kernelRepresentative]
  · by_cases inside : d ≤ k ∧ k < powers i
    · rw [show (mulHPow d (kernelRepresentative data)).coeff (.inr (i,k)) =
          (kernelRepresentative data).coeff (.inr (i,k-d)) from ite_eq_left inside]
      exact dite_eq_right (show ¬ (powers i - d ≤ k-d ∧ k-d < powers i) by omega)
    · simp [mulHPow, inside]

private def lowRepresentative {d : Nat} (data : ConeSlot powers d → Rat) : Element powers where
  coeff
    | .inl k => if h : k < d then data (.free ⟨k, h⟩) else 0
    | .inr (i, k) => if h : k < min d (powers i) then data (.torsion ⟨i, ⟨k, h⟩⟩) else 0
  freeSupport := ⟨d, fun _ hk => dite_eq_right (by omega)⟩
  torsionSupport i k outside := dite_eq_right (by omega)

/-- Insert the finite coordinates into a pair of representatives. -/
def coneRepresentative {d : Nat} (data : ConeSlot powers d → Rat) : ConeCycle powers d :=
  (⟨kernelRepresentative data, kernelRepresentative_closed data⟩, lowRepresentative data)

theorem coneCoordinates_representative {d : Nat} (data : ConeSlot powers d → Rat) :
    coneCoordinates (coneRepresentative data) = data := by
  funext s
  rcases s with k | ⟨i, k⟩ | ⟨i, k⟩
  · simp [coneCoordinates, coneRepresentative, lowRepresentative, k.isLt]
  · have inside : powers i - d ≤ powers i - d + (k : Nat) ∧ powers i - d + (k : Nat) < powers i := by
      have := k.isLt
      omega
    change (if h : powers i - d ≤ powers i - d + (k : Nat) ∧ powers i - d + (k : Nat) < powers i then
      data (.kernel ⟨i, ⟨powers i - d + (k : Nat) - (powers i - d), by omega⟩⟩) else 0) = _
    rw [dite_eq_left inside]
    have slot : (⟨powers i - d + (k : Nat) - (powers i - d), by omega⟩ : Fin (min d (powers i))) = k :=
      Fin.ext (by change powers i - d + (k : Nat) - (powers i - d) = k; omega)
    rw [slot]
  · simp [coneCoordinates, coneRepresentative, lowRepresentative, k.isLt]

/-- Boundaries are the images of the cone differential `d(u,v) = (0,H^d u)`. -/
def ConeRelated {d : Nat} (z w : ConeCycle powers d) : Prop :=
  z.1 = w.1 ∧ ∃ u, mulHPow d u = subScaled z.2 1 w.2

private theorem eq_of_sub_eq_zero {a b : Rat} (h : a - b = 0) : a = b := by
  calc
    a = a - b + b := Rat.sub_add_cancel.symm
    _ = b := by rw [h, Rat.zero_add]

/-- The selected coordinates distinguish cone cycles exactly modulo boundaries. -/
theorem coneRelated_iff_coordinates_eq {d : Nat} (z w : ConeCycle powers d) :
    ConeRelated z w ↔ coneCoordinates z = coneCoordinates w := by
  constructor
  · rintro ⟨first, boundary⟩
    obtain ⟨free, torsion⟩ := (mem_image_mulHPow d _).mp boundary
    funext slot
    rcases slot with k | ⟨i,k⟩ | ⟨i,k⟩
    · apply eq_of_sub_eq_zero
      simpa only [coneCoordinates, subScaled, Rat.one_mul] using free k
    · simp only [coneCoordinates, first]
    · apply eq_of_sub_eq_zero
      simpa only [coneCoordinates, subScaled, Rat.one_mul] using torsion i k
  · intro same
    constructor
    · apply Subtype.ext
      ext s
      rcases s with k | ⟨i,k⟩
      · rw [ker_mulHPow_free z.1.property, ker_mulHPow_free w.1.property]
      · by_cases inside : k < powers i
        · by_cases below : k < powers i - d
          · rw [ker_mulHPow_below z.1.property i k below, ker_mulHPow_below w.1.property i k below]
          · let j : Fin (min d (powers i)) := ⟨k - (powers i - d), by omega⟩
            have selected := congrFun same (.kernel ⟨i,j⟩)
            change z.1.val.coeff (.inr (i, powers i - d + (j : Nat))) =
              w.1.val.coeff (.inr (i, powers i - d + (j : Nat))) at selected
            have slot : powers i - d + (j : Nat) = k := by dsimp [j]; omega
            rwa [slot] at selected
        · rw [z.1.val.torsionSupport i k (by omega), w.1.val.torsionSupport i k (by omega)]
    · apply (mem_image_mulHPow d _).mpr
      refine ⟨fun k => ?_, fun i k => ?_⟩
      · have selected := congrFun same (.free k)
        change z.2.coeff (.inl k) = w.2.coeff (.inl k) at selected
        simp [subScaled, Rat.one_mul, selected, Rat.sub_self]
      · have selected := congrFun same (.torsion ⟨i,k⟩)
        change z.2.coeff (.inr (i,k)) = w.2.coeff (.inr (i,k)) at selected
        simp [subScaled, Rat.one_mul, selected, Rat.sub_self]

private def coneSetoid (powers : Fin m → Nat) (d : Nat) : Setoid (ConeCycle powers d) where
  r := ConeRelated
  iseqv := by
    constructor
    · intro z
      exact (coneRelated_iff_coordinates_eq z z).mpr rfl
    · intro z w rel
      exact (coneRelated_iff_coordinates_eq w z).mpr ((coneRelated_iff_coordinates_eq z w).mp rel).symm
    · intro z w x left right
      exact (coneRelated_iff_coordinates_eq z x).mpr
        (((coneRelated_iff_coordinates_eq z w).mp left).trans ((coneRelated_iff_coordinates_eq w x).mp right))

/-- Homology of the two-copy cone with differential `d(u,v) = (0,H^d u)`. -/
def ConeHomology (powers : Fin m → Nat) (d : Nat) := Quotient (coneSetoid powers d)

def coneClass {d : Nat} (z : ConeCycle powers d) : ConeHomology powers d := Quotient.mk _ z

/-- These finite rational coordinates are independent of the chosen cycle. -/
def homologyCoordinates {d : Nat} (z : ConeHomology powers d) : ConeSlot powers d → Rat :=
  Quotient.lift coneCoordinates (fun u v h => (coneRelated_iff_coordinates_eq u v).mp h) z

def homologyOfCoordinates {d : Nat} (data : ConeSlot powers d → Rat) : ConeHomology powers d :=
  coneClass (coneRepresentative data)

theorem homologyCoordinates_ofCoordinates {d : Nat} (data : ConeSlot powers d → Rat) :
    homologyCoordinates (homologyOfCoordinates data) = data := coneCoordinates_representative data

theorem homologyOfCoordinates_coordinates {d : Nat} (z : ConeHomology powers d) :
    homologyOfCoordinates (homologyCoordinates z) = z := by
  refine Quotient.inductionOn z fun u => ?_
  apply Quotient.sound
  exact (coneRelated_iff_coordinates_eq _ _).mpr (coneCoordinates_representative _)

private def coneSubScaled {d : Nat} (z : ConeCycle powers d) (a : Rat) (w : ConeCycle powers d) :
    ConeCycle powers d :=
  (⟨subScaled z.1.val a w.1.val, by rw [mulHPow_subScaled, z.1.property, w.1.property, subScaled_zero]⟩,
    subScaled z.2 a w.2)

private theorem coneCoordinates_subScaled {d : Nat} (z : ConeCycle powers d) (a : Rat) (w : ConeCycle powers d) :
    coneCoordinates (coneSubScaled z a w) = fun s => coneCoordinates z s - a * coneCoordinates w s := by
  funext s
  rcases s with k | ⟨i,k⟩ | ⟨i,k⟩ <;> rfl

/-- The linear combination `z - a • w` on the homology of the cone. -/
def homologySubScaled {d : Nat} (z : ConeHomology powers d) (a : Rat) (w : ConeHomology powers d) :
    ConeHomology powers d :=
  Quotient.liftOn₂ z w (fun z w => coneClass (coneSubScaled z a w)) (by
    intro z w z' w' first second
    apply Quotient.sound
    apply (coneRelated_iff_coordinates_eq _ _).mpr
    rw [coneCoordinates_subScaled, coneCoordinates_subScaled,
      (coneRelated_iff_coordinates_eq z z').mp first, (coneRelated_iff_coordinates_eq w w').mp second])

theorem homologyCoordinates_subScaled {d : Nat} (z : ConeHomology powers d) (a : Rat) (w : ConeHomology powers d) :
    homologyCoordinates (homologySubScaled z a w) = fun s => homologyCoordinates z s - a * homologyCoordinates w s :=
  Quotient.inductionOn₂ z w (fun z w => coneCoordinates_subScaled z a w)

/-- The bidegrees of the free generator and of the cyclic generators
before multiplying by any powers of H. -/
structure SummandDegrees (m : Nat) where
  free : Int × Int
  torsion : Fin m → Int × Int

def shiftQuantum (q : Int) (degree : Int × Int) : Int × Int := (degree.1, degree.2 + q)

def powerDegree (degree : Int × Int) (k : Nat) : Int × Int :=
  shiftQuantum (-2 * (k : Int)) degree

private def coefficientDegree (degrees : SummandDegrees m) : Coordinate m → Int × Int
  | .inl k => powerDegree degrees.free k
  | .inr (i,k) => powerDegree (degrees.torsion i) k

def sourceDegree (d : Nat) (degree : Int × Int) : Int × Int :=
  (degree.1 - 1, degree.2 - 2 * (d : Int))

/-- The cone source is shifted by (-1,-2d) so multiplication by
`H^d` is a cochain differential preserving the quantum degree. -/
def ConeSlot.bidegree {d : Nat} (degrees : SummandDegrees m) : ConeSlot powers d → Int × Int
  | .free k => powerDegree degrees.free k
  | .kernel ⟨i,k⟩ => sourceDegree d (powerDegree (degrees.torsion i) (powers i - d + k))
  | .torsion ⟨i,k⟩ => powerDegree (degrees.torsion i) k

/-- A cone cycle with both components supported in one bidegree. -/
def ConeCycle.homogeneous {d : Nat} (degrees : SummandDegrees m) (q : Int × Int)
    (z : ConeCycle powers d) : Prop :=
  (∀ s, sourceDegree d (coefficientDegree degrees s) ≠ q → z.1.val.coeff s = 0) ∧
  (∀ s, coefficientDegree degrees s ≠ q → z.2.coeff s = 0)

/-- The finite coordinates have the same bidegree as the cycle. -/
theorem coneCoordinates_homogeneous {d : Nat} {degrees : SummandDegrees m} {q : Int × Int}
    {z : ConeCycle powers d} (homogeneous : z.homogeneous degrees q) :
    ∀ s, s.bidegree degrees ≠ q → coneCoordinates z s = 0 := by
  intro slot away
  rcases slot with k | ⟨i,k⟩ | ⟨i,k⟩
  · exact homogeneous.2 (.inl k) away
  · exact homogeneous.1 (.inr (i,powers i - d + k)) away
  · exact homogeneous.2 (.inr (i,k)) away

/-- The explicit representative preserves the bidegree of the finite
coordinates, including the cone source shift. -/
theorem coneRepresentative_homogeneous {d : Nat} {degrees : SummandDegrees m} {q : Int × Int}
    {data : ConeSlot powers d → Rat} (homogeneous : ∀ s, s.bidegree degrees ≠ q → data s = 0) :
    (coneRepresentative data).homogeneous degrees q := by
  constructor
  · intro s away
    rcases s with k | ⟨i,k⟩
    · rfl
    · by_cases inside : powers i - d ≤ k ∧ k < powers i
      · have region : k - (powers i - d) < min d (powers i) := by omega
        let j : Fin (min d (powers i)) := ⟨k - (powers i - d), region⟩
        have read : (coneRepresentative data).1.val.coeff (.inr (i,k)) = data (.kernel ⟨i,j⟩) := dite_eq_left inside
        rw [read]
        apply homogeneous
        change sourceDegree d (powerDegree (degrees.torsion i) (powers i - d + (j : Nat))) ≠ q
        have index : powers i - d + (j : Nat) = k := by dsimp [j]; omega
        rw [index]
        exact away
      · exact dite_eq_right inside
  · intro s away
    rcases s with k | ⟨i,k⟩
    · by_cases inside : k < d
      · rw [show (coneRepresentative data).2.coeff (.inl k) = data (.free ⟨k,inside⟩) from dite_eq_left inside]
        exact homogeneous _ away
      · exact dite_eq_right inside
    · by_cases inside : k < min d (powers i)
      · rw [show (coneRepresentative data).2.coeff (.inr (i,k)) = data (.torsion ⟨i,⟨k,inside⟩⟩) from dite_eq_left inside]
        exact homogeneous _ away
      · exact dite_eq_right inside

/-- A cone homology class admits a homogeneous representative exactly
when its coordinates vanish outside the given bidegree. -/
theorem coneClass_hasBidegree_iff {d : Nat} (degrees : SummandDegrees m) (q : Int × Int)
    (h : ConeHomology powers d) :
    (∃ z, coneClass z = h ∧ z.homogeneous degrees q) ↔
      ∀ s, s.bidegree degrees ≠ q → homologyCoordinates h s = 0 := by
  constructor
  · rintro ⟨z, rfl, homogeneous⟩
    exact coneCoordinates_homogeneous homogeneous
  · intro homogeneous
    exact ⟨coneRepresentative (homologyCoordinates h), homologyOfCoordinates_coordinates h,
      coneRepresentative_homogeneous homogeneous⟩

private def torsionSlots (powers : Fin m → Nat) (d : Nat) : List (TorsionSlot powers d) :=
  (List.finRange m).flatMap (fun i => (List.finRange (min d (powers i))).map (Sigma.mk i))

private theorem torsionSlots_mem (d : Nat) (s : TorsionSlot powers d) : s ∈ torsionSlots powers d := by
  obtain ⟨i,k⟩ := s
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_finRange k)⟩

private theorem torsionSlots_nodup (d : Nat) : (torsionSlots powers d).Nodup := by
  unfold torsionSlots
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_finRange _).map _ (fun k l different same => different (by cases same; rfl))
  · apply (List.nodup_finRange m).imp
    intro i j different s hs t ht same
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
    exact different (congrArg Sigma.fst same)

/-- The basis slots of the cone homology in kernel and residue coordinates. -/
def coneSlots (powers : Fin m → Nat) (d : Nat) : List (ConeSlot powers d) :=
  (List.finRange d).map ConeSlot.free ++ (torsionSlots powers d).map ConeSlot.kernel ++
    (torsionSlots powers d).map ConeSlot.torsion

theorem mem_coneSlots (d : Nat) (s : ConeSlot powers d) : s ∈ coneSlots powers d := by
  cases s with
  | free k => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange k)))
  | kernel j => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (torsionSlots_mem d j)))
  | torsion j => exact List.mem_append_right _ (List.mem_map_of_mem (torsionSlots_mem d j))

theorem coneSlots_nodup (d : Nat) : (coneSlots powers d).Nodup := by
  unfold coneSlots
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (List.nodup_finRange d).map _ (fun _ _ h same => h (ConeSlot.free.inj same))
  · exact (torsionSlots_nodup d).map _ (fun _ _ h same => h (ConeSlot.kernel.inj same))
  · intro s hs t ht same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    contradiction
  · exact (torsionSlots_nodup d).map _ (fun _ _ h same => h (ConeSlot.torsion.inj same))
  · intro s hs t ht same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp hs with hs | hs <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs <;> contradiction

/-- The basis bidegrees of the actual cone homology, with multiplicity. -/
def coneDegreeTable (powers : Fin m → Nat) (degrees : SummandDegrees m) (d : Nat) : List (Int × Int) :=
  (coneSlots powers d).map (ConeSlot.bidegree degrees)

def freeDegreeBlock (d : Nat) (degree : Int × Int) : List (Int × Int) :=
  (List.finRange d).map (fun (k : Fin d) => powerDegree degree k)

def cyclicDegreeBlock (exponent d : Nat) (degree : Int × Int) : List (Int × Int) :=
  let indices := List.finRange (min d exponent)
  indices.map (fun (k : Fin (min d exponent)) => sourceDegree d (powerDegree degree (exponent - d + k))) ++
    indices.map (fun (k : Fin (min d exponent)) => powerDegree degree k)

private theorem map_finRange_eq_map_range {α : Type} (f : Nat → α) (d : Nat) :
    (List.finRange d).map (fun (i : Fin d) => f i.val) = (List.range d).map f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map, Fin.val_zero]
    exact congrArg (List.cons (f 0)) (ih (fun k => f (k+1)))

theorem freeDegreeBlock_eq (d : Nat) (degree : Int × Int) :
    freeDegreeBlock d degree = (List.range d).map (powerDegree degree) := map_finRange_eq_map_range _ _

theorem cyclicDegreeBlock_eq (exponent d : Nat) (degree : Int × Int) :
    cyclicDegreeBlock exponent d degree = (List.range (min d exponent)).map
      (fun k => sourceDegree d (powerDegree degree (exponent - d + k))) ++
      (List.range (min d exponent)).map (powerDegree degree) := by
  dsimp only [cyclicDegreeBlock]
  rw [map_finRange_eq_map_range (fun k => sourceDegree d (powerDegree degree (exponent - d + k))),
    map_finRange_eq_map_range (powerDegree degree)]

theorem perm_interchange_middle {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a

theorem flatMap_append_blocks {α β : Type} (xs : List α) (f g : α → List β) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun i => f i ++ g i) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons i rest ih =>
    simp only [List.flatMap_cons]
    exact (perm_interchange_middle _ _ _ _).trans (ih.append_left (f i ++ g i))

/-- Group the bidegrees by free and cyclic summands. -/
theorem coneDegreeTable_perm_blocks (degrees : SummandDegrees m) (d : Nat) :
    (coneDegreeTable powers degrees d).Perm (freeDegreeBlock d degrees.free ++
      (List.finRange m).flatMap (fun i => cyclicDegreeBlock (powers i) d (degrees.torsion i))) := by
  unfold coneDegreeTable coneSlots torsionSlots freeDegreeBlock cyclicDegreeBlock
  simp only [List.map_append, List.map_map, List.map_flatMap]
  rw [List.append_assoc]
  exact (flatMap_append_blocks _ _ _).append_left _

/-- The number of independent rational coordinates in the cone homology. -/
def coneRank (powers : Fin m → Nat) (d : Nat) : Nat := (coneSlots powers d).length

/-- The basis slots in their enumeration order. -/
def coneSlotAt (powers : Fin m → Nat) (d : Nat) (i : Fin (coneRank powers d)) : ConeSlot powers d :=
  (coneSlots powers d).get i

theorem coneSlotAt_bijective (powers : Fin m → Nat) (d : Nat) :
    Function.Injective (coneSlotAt powers d) ∧ Function.Surjective (coneSlotAt powers d) := by
  constructor
  · intro i j same
    exact Fin.ext ((coneSlots_nodup d).getElem_inj.mp same)
  · intro s
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp (mem_coneSlots d s)
    exact ⟨⟨i, hi⟩, h⟩

/-- The cone homology has exactly `coneRank powers d` rational coordinates. -/
def homologyFinCoordinates {d : Nat} (z : ConeHomology powers d) : Fin (coneRank powers d) → Rat :=
  fun i => homologyCoordinates z (coneSlotAt powers d i)

theorem homologyFinCoordinates_bijective (powers : Fin m → Nat) (d : Nat) :
    let coordinates := homologyFinCoordinates (powers := powers) (d := d)
    Function.Injective coordinates ∧ Function.Surjective coordinates := by
  have slots := coneSlotAt_bijective powers d
  constructor
  · intro z w same
    have coordinates : homologyCoordinates z = homologyCoordinates w := by
      funext s
      obtain ⟨i, rfl⟩ := slots.2 s
      exact congrFun same i
    rw [← homologyOfCoordinates_coordinates z, coordinates, homologyOfCoordinates_coordinates]
  · intro v
    let index (s : ConeSlot powers d) := (slots.2 s).choose
    refine ⟨homologyOfCoordinates (fun s => v (index s)), ?_⟩
    funext i
    unfold homologyFinCoordinates
    rw [homologyCoordinates_ofCoordinates]
    have same := (slots.2 (coneSlotAt powers d i)).choose_spec
    exact congrArg v (slots.1 same)

theorem homologyFinCoordinates_subScaled {d : Nat} (z : ConeHomology powers d) (a : Rat)
    (w : ConeHomology powers d) :
    homologyFinCoordinates (homologySubScaled z a w) = fun i =>
      homologyFinCoordinates z i - a * homologyFinCoordinates w i := by
  funext i
  exact congrFun (homologyCoordinates_subScaled z a w) (coneSlotAt powers d i)

theorem coneRank_eq (powers : Fin m → Nat) (d : Nat) :
    coneRank powers d = d + 2 * ((List.ofFn powers).map (min d)).sum := by
  simp only [coneRank, coneSlots, torsionSlots, List.length_append, List.length_map,
    List.length_flatMap, List.finRange, List.map_ofFn, List.length_ofFn, Function.comp_def]
  omega

private theorem sum_min_one (exponents : List Nat) (positive : ∀ k ∈ exponents, 0 < k) :
    (exponents.map (min 1)).sum = exponents.length := by
  induction exponents with
  | nil => rfl
  | cons k ks ih =>
    have hp := positive k List.mem_cons_self
    have rest := ih (fun a ha => positive a (List.mem_cons_of_mem k ha))
    simp [Nat.min_eq_left (show 1 ≤ k by omega), rest, Nat.add_comm]

private theorem sum_min_two_add_count_one (exponents : List Nat) (positive : ∀ k ∈ exponents, 0 < k) :
    (exponents.map (min 2)).sum + exponents.count 1 = 2 * exponents.length := by
  induction exponents with
  | nil => rfl
  | cons k ks ih =>
    have hp := positive k List.mem_cons_self
    have rest := ih (fun a ha => positive a (List.mem_cons_of_mem k ha))
    by_cases one : k = 1
    · subst k
      simp
      omega
    · simp [Nat.min_eq_left (show 2 ≤ k by omega), one]
      omega

private theorem exponents_positive (positive : ∀ i, 0 < powers i) : ∀ k ∈ List.ofFn powers, 0 < k := by
  intro k hk
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
  exact positive i

/-- The first cone contributes one free residue and two slots per
nonzero cyclic summand. -/
theorem coneRank_one (positive : ∀ i, 0 < powers i) : coneRank powers 1 = 1 + 2 * m := by
  rw [coneRank_eq, sum_min_one _ (exponents_positive positive), List.length_ofFn]

/-- The second cone has twice the rank of the first except that each
summand of exponent one contributes two fewer slots. -/
theorem coneRank_two_balance (positive : ∀ i, 0 < powers i) :
    coneRank powers 2 + 2 * (List.ofFn powers).count 1 = 2 * coneRank powers 1 := by
  rw [coneRank_eq powers 2, coneRank_one positive]
  have sum := sum_min_two_add_count_one (List.ofFn powers) (exponents_positive positive)
  rw [List.length_ofFn] at sum
  omega

end Jones.Khovanov.TangleModule
