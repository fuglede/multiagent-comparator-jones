import Proofs.KhovanovRationalBoundaryRank

/-! Independent homology classes for a filtered perturbation give
independent classes for its leading differential. -/

namespace Jones.Khovanov.RationalFiltration

open IntegralRank (IndependentRationalCycles rationalCombination)

abbrev Cochain (α : Type) := α → Rat

variable {α β γ : Type}

def zero : Cochain α := fun _ => 0
def add (u v : Cochain α) : Cochain α := fun x => u x + v x
def sub (u v : Cochain α) : Cochain α := fun x => u x - v x
def neg (u : Cochain α) : Cochain α := fun x => -u x
def scale (a : Rat) (u : Cochain α) : Cochain α := fun x => a * u x

@[simp] theorem add_zero (v : Cochain α) : add v zero = v := funext (fun x => Rat.add_zero (v x))

structure Linear (α : Type) (β : Type := α) where
  map : Cochain α → Cochain β
  map_add : ∀ u v, map (add u v) = add (map u) (map v)
  map_scale : ∀ a v, map (scale a v) = scale a (map v)

instance : CoeFun (Linear α β) (fun _ => Cochain α → Cochain β) := ⟨Linear.map⟩

@[simp] theorem Linear.map_zero (f : Linear α β) : f zero = zero := by
  have h := f.map_scale 0 zero
  change f (scale 0 zero) = scale 0 (f zero) at h
  have vanish {τ : Type} (v : Cochain τ) : scale 0 v = zero := funext (fun x => Rat.zero_mul (v x))
  rw [vanish, vanish] at h
  exact h

theorem Linear.map_neg (f : Linear α β) (v : Cochain α) : f (neg v) = neg (f v) := by
  have asScale {τ : Type} (w : Cochain τ) : scale (-1) w = neg w := by
    funext x
    change (-1 : Rat) * w x = -w x
    rw [Rat.neg_mul, Rat.one_mul]
  simpa only [asScale] using f.map_scale (-1) v

theorem Linear.map_sub (f : Linear α β) (u v : Cochain α) : f (sub u v) = sub (f u) (f v) := by
  have asAdd {τ : Type} (u v : Cochain τ) : sub u v = add u (neg v) := funext (fun x => Rat.sub_eq_add_neg _ _)
  rw [asAdd, f.map_add, f.map_neg, asAdd]

def Linear.plus (f g : Linear α β) : Linear α β where
  map := fun v => add (f v) (g v)
  map_add u v := by
    change add (f (add u v)) (g (add u v)) = _
    rw [f.map_add, g.map_add]
    funext x
    unfold add
    grind
  map_scale a v := by
    change add (f (scale a v)) (g (scale a v)) = _
    rw [f.map_scale, g.map_scale]
    funext x
    exact (Rat.mul_add a (f v x) (g v x)).symm

def Linear.minus (f g : Linear α β) : Linear α β where
  map := fun v => sub (f v) (g v)
  map_add u v := by
    change sub (f (add u v)) (g (add u v)) = _
    rw [f.map_add, g.map_add]
    funext x
    unfold add sub
    grind
  map_scale a v := by
    change sub (f (scale a v)) (g (scale a v)) = _
    rw [f.map_scale, g.map_scale]
    funext x
    unfold sub scale
    grind

def Linear.comp (f : Linear β γ) (g : Linear α β) : Linear α γ where
  map := fun v => f (g v)
  map_add u v := by
    change f (g (add u v)) = _
    rw [g.map_add, f.map_add]
  map_scale a v := by
    change f (g (scale a v)) = _
    rw [g.map_scale, f.map_scale]

def Linear.identity (α : Type) : Linear α where
  map := id
  map_add _ _ := rfl
  map_scale _ _ := rfl

def Linear.null (α : Type) : Linear α where
  map := fun _ => zero
  map_add _ _ := (add_zero zero).symm
  map_scale a _ := funext (fun _ => (Rat.mul_zero a).symm)

def onePlus (f : Linear α) : Linear α where
  map := fun v => add v (f v)
  map_add u v := by
    change add (add u v) (f (add u v)) = _
    rw [f.map_add]
    funext x
    unfold add
    grind
  map_scale a v := by
    change add (scale a v) (f (scale a v)) = _
    rw [f.map_scale]
    funext x
    exact (Rat.mul_add a (v x) (f v x)).symm

theorem Linear.map_sum (f : Linear α β) (indices : List ι) (v : ι → Cochain α) (c : ι → Rat) :
    f (fun x => (indices.map fun i => c i * v i x).sum) =
      fun x => (indices.map fun i => c i * f (v i) x).sum := by
  induction indices with
  | nil => exact f.map_zero
  | cons i rest ih =>
    change f (add (scale (c i) (v i)) (fun x => (rest.map fun i => c i * v i x).sum)) = _
    rw [f.map_add, f.map_scale, ih]
    rfl

theorem Linear.rationalCombination (f : Linear α β) {k : Nat} (v : Fin k → Cochain α) (c : Fin k → Rat) :
    f (rationalCombination v c) = rationalCombination (fun i => f (v i)) c :=
  f.map_sum (List.finRange k) v c

/-- Iterate an endomorphism, starting at the identity. -/
def iterate (f : Cochain α → Cochain α) : Nat → Cochain α → Cochain α
  | 0, v => v
  | k+1, v => f (iterate f k v)

private def geometric (N : Linear α) : Nat → Cochain α → Cochain α
  | 0, _ => zero
  | k+1, v => sub v (N (geometric N k v))

private theorem geometric_remainder (N : Linear α) (k : Nat) (v : Cochain α) :
    sub v (onePlus N (geometric N k v)) = iterate (fun w => neg (N w)) k v := by
  induction k with
  | zero =>
    change sub v (add zero (N zero)) = v
    rw [N.map_zero]
    funext x
    simp [sub, add, zero, Rat.sub_eq_add_neg, Rat.add_zero, Rat.neg_zero]
  | succ k ih =>
    change sub v (add (sub v (N (geometric N k v))) (N (sub v (N (geometric N k v))))) =
      neg (N (iterate (fun w => neg (N w)) k v))
    rw [← ih]
    change _ = neg (N (sub v (add (geometric N k v) (N (geometric N k v)))))
    rw [N.map_sub, N.map_sub, N.map_add]
    funext x
    unfold sub add neg
    grind

/-- If powers of the negative perturbation vanish, the finite geometric
series supplies a linear inverse to `1 + N`. -/
theorem inverse_onePlus (N : Linear α) (k : Nat)
    (nilpotent : ∀ v, iterate (fun w => neg (N w)) k v = zero) :
    ∃ J : Linear α, (∀ v, onePlus N (J v) = v) ∧ Function.Injective (onePlus N) := by
  have right (v : Cochain α) : onePlus N (geometric N k v) = v := by
    have h := geometric_remainder N k v
    rw [nilpotent] at h
    funext x
    have atX := congrFun h x
    change v x - onePlus N (geometric N k v) x = 0 at atX
    grind
  have trivial (v : Cochain α) (h : onePlus N v = zero) : v = zero := by
    have fixed : neg (N v) = v := by
      funext x
      have atX := congrFun h x
      change v x + N v x = 0 at atX
      change -(N v x) = v x
      grind
    have stays (j : Nat) : iterate (fun w => neg (N w)) j v = v := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate, ih, fixed]
    exact (stays k).symm.trans (nilpotent v)
  have injective : Function.Injective (onePlus N) := by
    intro u v eq
    have z := trivial (sub u v) (by
      rw [(onePlus N).map_sub, eq]
      funext x
      exact Rat.sub_self)
    funext x
    have atX := congrFun z x
    change u x - v x = 0 at atX
    grind
  let J : Linear α := {
    map := geometric N k
    map_add := fun u v => injective (by rw [right, (onePlus N).map_add, right, right])
    map_scale := fun a v => injective (by rw [right, (onePlus N).map_scale, right]) }
  exact ⟨J, right, injective⟩

/-- A contraction onto a chosen complement representing ordinary
homology. The projection kills boundaries and is the identity on the
homology representatives. -/
structure Contraction (d : Linear α) where
  homotopy : Linear α
  project : Linear α
  cycle : ∀ v, d (project v) = zero
  boundary : ∀ v, project (d v) = zero
  project_idempotent : ∀ v, project (project v) = project v
  identity : ∀ v, add (add (d (homotopy v)) (homotopy (d v))) (project v) = v

private theorem perturbed_apply_delta (d δ : Linear α) (baseSquare : ∀ v, d (d v) = zero)
    (totalSquare : ∀ v, (d.plus δ) ((d.plus δ) v) = zero) (v : Cochain α) :
    (d.plus δ) (δ v) = neg (δ (d v)) := by
  have h := totalSquare v
  change (d.plus δ) (add (d v) (δ v)) = zero at h
  rw [(d.plus δ).map_add] at h
  change add (add (d (d v)) (δ (d v))) ((d.plus δ) (δ v)) = zero at h
  rw [baseSquare] at h
  funext x
  have atX := congrFun h x
  change 0 + δ (d v) x + (d.plus δ) (δ v) x = 0 at atX
  change (d.plus δ) (δ v) x = -(δ (d v) x)
  grind

private theorem tilted_differential (d δ : Linear α) (c : Contraction d)
    (baseSquare : ∀ v, d (d v) = zero) (totalSquare : ∀ v, (d.plus δ) ((d.plus δ) v) = zero)
    (v : Cochain α) :
    (d.plus δ) (onePlus (δ.comp c.homotopy) v) =
      add (onePlus (δ.comp c.homotopy) (d v)) (δ (c.project v)) := by
  change (d.plus δ) (add v (δ (c.homotopy v))) = _
  rw [(d.plus δ).map_add, perturbed_apply_delta d δ baseSquare totalSquare]
  have projected := congrArg δ.map (c.identity v)
  rw [δ.map_add, δ.map_add] at projected
  funext x
  have h := congrFun projected x
  change δ (d (c.homotopy v)) x + δ (c.homotopy (d v)) x + δ (c.project v) x = δ v x at h
  change d v x + δ v x + -(δ (d (c.homotopy v)) x) = d v x + δ (c.homotopy (d v)) x + δ (c.project v) x
  grind

/-- A family of independent homology classes for a perturbation gives
the same number of independent classes for the leading differential. -/
theorem independent_cycles_of_perturbation (d δ : Linear α) (c : Contraction d)
    (baseSquare : ∀ v, d (d v) = zero) (totalSquare : ∀ v, (d.plus δ) ((d.plus δ) v) = zero)
    (J : Linear α) (right : ∀ v, onePlus (δ.comp c.homotopy) (J v) = v)
    (injective : Function.Injective (onePlus (δ.comp c.homotopy)))
    {r : Nat} (cycles : Fin r → Cochain α) (classes : IndependentRationalCycles (d.plus δ).map cycles) :
    IndependentRationalCycles d.map (fun i => c.project (J (cycles i))) := by
  refine ⟨fun i => c.cycle _, ?_⟩
  intro coeff boundary holds
  let total := d.plus δ
  let z := rationalCombination cycles coeff
  let w := J z
  have cycle : total z = zero := by
    change total (rationalCombination cycles coeff) = zero
    rw [total.rationalCombination]
    have closed : (fun i => total (cycles i)) = fun _ => zero := funext classes.1
    rw [closed]
    funext x
    simp only [rationalCombination, zero, Rat.mul_zero]
    induction List.finRange r <;> simp_all [Rat.zero_add]
  have projectEq : c.project w = d boundary := by
    change c.project (J (rationalCombination cycles coeff)) = _
    rw [J.rationalCombination, c.project.rationalCombination]
    exact holds.symm
  have projectZero : c.project w = zero := by
    have hit := congrArg c.project.map projectEq
    rwa [c.project_idempotent, c.boundary] at hit
  have tiltCycle := tilted_differential d δ c baseSquare totalSquare w
  rw [right, cycle, projectZero, δ.map_zero] at tiltCycle
  have tiltedZero : onePlus (δ.comp c.homotopy) (d w) = onePlus (δ.comp c.homotopy) zero := by
    have equality : onePlus (δ.comp c.homotopy) (d w) = zero := by
      simpa only [add_zero] using tiltCycle.symm
    simpa only [Linear.map_zero] using equality
  have ordinaryCycle : d w = zero := injective tiltedZero
  have identity := c.identity w
  rw [ordinaryCycle, c.homotopy.map_zero, projectZero] at identity
  have filled : d (c.homotopy w) = w := by simpa only [add_zero] using identity
  have eq : total (c.homotopy w) = z := by
    change add (d (c.homotopy w)) (δ (c.homotopy w)) = z
    rw [filled]
    exact right z
  exact classes.2 coeff (c.homotopy w) eq

/-- A cochain in filtration `p` has no coordinates below `p`. -/
def Filtered (grade : α → Int) (p : Int) (v : Cochain α) : Prop :=
  ∀ x, grade x < p → v x = 0

def Preserves (grade : α → Int) (f : Linear α) : Prop :=
  ∀ p v, Filtered grade p v → Filtered grade p (f v)

def Raises (grade : α → Int) (f : Linear α) : Prop :=
  ∀ p v, Filtered grade p v → Filtered grade (p+1) (f v)

private theorem bounded_grades (basis : List α) (grade : α → Int) :
    ∃ lower upper : Int, lower ≤ upper ∧ ∀ x ∈ basis, lower ≤ grade x ∧ grade x ≤ upper := by
  induction basis with
  | nil => exact ⟨0, 0, by decide, by simp⟩
  | cons a rest ih =>
    obtain ⟨lower, upper, ordered, bounds⟩ := ih
    refine ⟨min lower (grade a), max upper (grade a), ?_, ?_⟩
    · omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | atRest
      · omega
      · obtain ⟨below, above⟩ := bounds x atRest
        omega

private theorem iterate_filtered (grade : α → Int) (f : Linear α) (raises : Raises grade f)
    (k : Nat) (p : Int) {v : Cochain α} (given : Filtered grade p v) :
    Filtered grade (p + k) (iterate (fun w => neg (f w)) k v) := by
  induction k with
  | zero => simpa [iterate] using given
  | succ k ih =>
    have step := raises (p+k) (iterate (fun w => neg (f w)) k v) ih
    intro x below
    change -(f (iterate (fun w => neg (f w)) k v) x) = 0
    rw [step x (by omega), Rat.neg_zero]

theorem nilpotent_of_raises (basis : List α) (complete : ∀ x, x ∈ basis)
    (grade : α → Int) (f : Linear α) (raises : Raises grade f) :
    ∃ k : Nat, ∀ v, iterate (fun w => neg (f w)) k v = zero := by
  obtain ⟨lower, upper, ordered, bounds⟩ := bounded_grades basis grade
  let k := (upper - lower).toNat + 1
  refine ⟨k, fun v => funext ?_⟩
  intro x
  have starts : Filtered grade lower v := fun y below =>
    (Int.not_lt_of_ge (bounds y (complete y)).1 below).elim
  have ends := iterate_filtered grade f raises k lower starts
  have above := (bounds x (complete x)).2
  apply ends x
  dsimp [k]
  omega

/-- A finite filtered perturbation gives at least as many independent
homology classes on the leading page as on the total complex. -/
theorem independent_cycles_of_filtered_perturbation
    (basis : List α) (complete : ∀ x, x ∈ basis) (grade : α → Int)
    (d δ : Linear α) (c : Contraction d)
    (baseSquare : ∀ v, d (d v) = zero) (totalSquare : ∀ v, (d.plus δ) ((d.plus δ) v) = zero)
    (preserves : Preserves grade c.homotopy) (raises : Raises grade δ)
    {r : Nat} (cycles : Fin r → Cochain α) (classes : IndependentRationalCycles (d.plus δ).map cycles) :
    ∃ leading : Fin r → Cochain α, IndependentRationalCycles d.map leading := by
  have compositeRaises : Raises grade (δ.comp c.homotopy) :=
    fun p v h => raises p _ (preserves p v h)
  obtain ⟨k, nilpotent⟩ := nilpotent_of_raises basis complete grade _ compositeRaises
  obtain ⟨J, right, injective⟩ := inverse_onePlus _ k nilpotent
  exact ⟨fun i => c.project (J (cycles i)),
    independent_cycles_of_perturbation d δ c baseSquare totalSquare J right injective cycles classes⟩

end Jones.Khovanov.RationalFiltration
