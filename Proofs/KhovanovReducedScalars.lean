import Proofs.KhovanovRationalBoundaryRank

/-! The marked-X subcomplex over the integers and over the rationals. -/

namespace Jones.Khovanov.ReducedScalars

open UnreducedCube (parity signedCoefficient)

variable {n : Nat} {word : BraidWord n}

abbrev State (word : BraidWord n) := ConcreteCube.State word

/-- Put a reduced vector in the X-labeled marked summand. -/
def includeVector [OfNat α 0] (v : State word → α) : UnreducedCube.State word → α :=
  fun s => if s.2 then v s.1 else 0

private theorem include_injective [OfNat α 0] :
    Function.Injective (includeVector : (State word → α) → UnreducedCube.State word → α) := by
  intro u v eq
  funext t
  exact congrFun eq (t, true)

private theorem signedCoefficient_mark_cross (s t : State word) :
    signedCoefficient (s, true) (t, false) = 0 := by
  have coefficient (i : Fin word.length) : (UnreducedCube.edge i (s, true)).count (t, false) = 0 := by
    apply List.count_eq_zero.mpr
    intro member
    have listed := (UnreducedCube.marked_edge i s).mem_iff.mp member
    obtain ⟨r, _, eq⟩ := List.mem_map.mp listed
    exact Bool.false_ne_true (congrArg Prod.snd eq.symm)
  unfold signedCoefficient
  simp [coefficient, UnreducedCube.sum_const_zero]

/-- Restrict the signed differential to the integral marked-X summand. -/
def signedDifferential (v : State word → Int) : State word → Int :=
  fun t => UnreducedCube.signedDifferential (includeVector v) (t, true)

theorem include_signedDifferential (v : State word → Int) :
    UnreducedCube.signedDifferential (includeVector v) = includeVector (signedDifferential v) := by
  funext t
  obtain ⟨t, label⟩ := t
  cases label with
  | true => rfl
  | false =>
    change ((UnreducedCube.states word).map fun s => includeVector v s * signedCoefficient s (t, false)).sum = 0
    have zero (s : UnreducedCube.State word) : includeVector v s * signedCoefficient s (t, false) = 0 := by
      obtain ⟨s, label⟩ := s
      cases label <;> simp [includeVector, signedCoefficient_mark_cross]
    simp [zero, UnreducedCube.sum_const_zero]

theorem signedDifferential_square (v : State word → Int) : signedDifferential (signedDifferential v) = fun _ => 0 := by
  apply include_injective
  rw [← include_signedDifferential, ← include_signedDifferential, UnreducedCube.signedDifferential_square]
  funext t
  simp [includeVector]

theorem signedDifferential_zero (word : BraidWord n) : signedDifferential (fun _ : State word => 0) = fun _ => 0 := by
  have h : includeVector (fun _ : State word => (0 : Int)) = fun _ => 0 := by funext t; simp [includeVector]
  unfold signedDifferential
  rw [h, UnreducedCube.signedDifferential_zero]

theorem signedDifferential_add (u v : State word → Int) :
    signedDifferential (fun t => u t + v t) = fun t => signedDifferential u t + signedDifferential v t := by
  have h : includeVector (fun t => u t + v t) = fun t => includeVector u t + includeVector v t := by
    funext t
    cases h : t.2 <;> simp [includeVector, h]
  unfold signedDifferential
  rw [h, UnreducedCube.signedDifferential_add]

theorem signedDifferential_scale (a : Int) (v : State word → Int) :
    signedDifferential (fun t => a * v t) = fun t => a * signedDifferential v t := by
  have h : includeVector (fun t => a * v t) = fun t => a * includeVector v t := by
    funext t
    cases h : t.2 <;> simp [includeVector, h]
  unfold signedDifferential
  rw [h, UnreducedCube.signedDifferential_scale]

def modTwo (v : State word → Int) : Pivot.Vector (State word) := fun s => parity (v s)

private theorem modTwo_include (v : State word → Int) :
    UnreducedCube.modTwo (includeVector v) = UnreducedCube.includeVector (modTwo v) := by
  funext s
  obtain ⟨s, label⟩ := s
  cases label <;> rfl

theorem modTwo_signedDifferential (v : State word → Int) :
    modTwo (signedDifferential v) = (LinearizedCube.complex word).d (modTwo v) := by
  apply UnreducedCube.includeVector_injective
  rw [← modTwo_include, ← include_signedDifferential, UnreducedCube.modTwo_signedDifferential,
    modTwo_include, UnreducedCube.include_chain]

def rationalDifferential (v : State word → Rat) : State word → Rat :=
  fun t => UnreducedCube.rationalDifferential (includeVector v) (t, true)

theorem include_rationalDifferential (v : State word → Rat) :
    UnreducedCube.rationalDifferential (includeVector v) = includeVector (rationalDifferential v) := by
  funext t
  obtain ⟨t, label⟩ := t
  cases label with
  | true => rfl
  | false =>
    change ((UnreducedCube.states word).map fun s => includeVector v s * (signedCoefficient s (t, false) : Rat)).sum = 0
    have zero (s : UnreducedCube.State word) : includeVector v s * (signedCoefficient s (t, false) : Rat) = 0 := by
      obtain ⟨s, label⟩ := s
      cases label <;> simp [includeVector, signedCoefficient_mark_cross]
    simp only [zero]
    generalize UnreducedCube.states word = basis
    induction basis <;> simp_all [Rat.zero_add]

theorem rationalDifferential_square (v : State word → Rat) :
    rationalDifferential (rationalDifferential v) = fun _ => 0 := by
  apply include_injective
  rw [← include_rationalDifferential, ← include_rationalDifferential, UnreducedCube.rationalDifferential_square]
  funext t
  simp [includeVector]

theorem rationalize_signedDifferential (v : State word → Int) :
    (fun t => (signedDifferential v t : Rat)) = rationalDifferential (fun t => (v t : Rat)) := by
  have compatible : UnreducedCube.rationalize (includeVector v) = includeVector (fun t => (v t : Rat)) := by
    funext t
    obtain ⟨t, label⟩ := t
    cases label <;> rfl
  have h := UnreducedCube.rationalize_signedDifferential (includeVector v)
  rw [compatible] at h
  funext t
  exact congrFun h (t, true)

theorem rationalDifferential_scale (a : Rat) (v : State word → Rat) :
    rationalDifferential (fun t => a * v t) = fun t => a * rationalDifferential v t := by
  have compatible : includeVector (fun t => a * v t) = fun t => a * includeVector v t := by
    funext t
    cases h : t.2 <;> simp [includeVector, h, Rat.mul_zero]
  unfold rationalDifferential
  rw [compatible, UnreducedCube.rationalDifferential_scale]

private def binaryLift (v : Pivot.Vector (State word)) : State word → Int := fun t => if v t then 1 else 0

private theorem modTwo_binaryLift (v : Pivot.Vector (State word)) : modTwo (binaryLift v) = v := by
  funext t
  unfold modTwo binaryLift
  cases v t <;> decide

/-- A family whose classes are independent in the reduced rational braid cube. -/
abbrev IndependentRationalCycles (word : BraidWord n) {r : Nat} (cycles : Fin r → State word → Rat) :=
  IntegralRank.IndependentRationalCycles rationalDifferential cycles

/-- The computed reduced mod-two rank bounds the reduced rational
rank of the same concrete cube. -/
theorem rational_rank_le_modTwo (b : Braid) {r : Nat} (cycles : Fin r → State b.word → Rat)
    (classes : IndependentRationalCycles b.word cycles) : r ≤ (Reduction.homologyDegrees b).length := by
  let c := Reduction.ofBraid b
  obtain ⟨preimages, independent⟩ := IntegralRank.independent_boundaries_of_reduce c
  let lifts (i : Fin (Reduction.reduce c).pivots) := binaryLift (preimages i)
  have family : (fun i => modTwo (signedDifferential (lifts i))) = (fun i => c.differential.d (preimages i)) := by
    funext i
    rw [modTwo_signedDifferential]
    exact congrArg c.differential.d (modTwo_binaryLift (preimages i))
  have liftIndependent : IntegralRank.IntegralIndependent (fun i => signedDifferential (lifts i)) :=
    IntegralRank.integralIndependent_of_binaryIndependent _ (by
      change IntegralRank.BinaryIndependent (fun i => modTwo (signedDifferential (lifts i)))
      rwa [family])
  obtain ⟨integral, integralClasses⟩ := IntegralRank.independentCycles_of_rational
    (ConcreteCube.states b.word) ConcreteCube.mem_states signedDifferential rationalDifferential
      rationalize_signedDifferential rationalDifferential_scale cycles classes
  have upper := IntegralRank.boundary_rank_bound (ConcreteCube.states b.word) ConcreteCube.mem_states
    signedDifferential signedDifferential_square (signedDifferential_zero b.word)
    signedDifferential_add signedDifferential_scale lifts liftIndependent integral integralClasses
  have size := (Reduction.reduce c).basisSize
  have original : c.nodes.length = (ConcreteCube.states b.word).length := rfl
  have terminal : (Reduction.reduce c).terminal.nodes.length = (Reduction.homologyDegrees b).length := by
    simp [c, Reduction.homologyDegrees, Reduction.braidNormalForm, Reduction.FiniteComplex.degreeTable]
  rw [original, terminal] at size
  omega

end Jones.Khovanov.ReducedScalars
