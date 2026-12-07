import Proofs.FourSymbolPermutationColoring
import Proofs.QuadraticExtension
import Proofs.FiniteRingSum

/-!
# Tetrahedral colorings of unit-Jones knots

The three-cycles divide into two conjugation classes inside the even
permutations. Each class is the same affine palette over the four-element
field, with the two coordinate labellings fixed below.
-/

namespace Jones.TemperleyLiebZero.Tensor.FourSymbols

open Lean.Grind FiniteRingSum
open Permutations (shape)

/-- The four-element field with generator satisfying `a² = a + 1`. -/
abbrev F4 := Quadratic (1 : Fin 2) 1

namespace F4

/-- The generator and its inverse are the two nontrivial units. -/
def generator : F4 := Quadratic.generator
def generatorInverse : F4 := generator + 1

theorem generator_mul_inverse : generator * generatorInverse = 1 := by decide +kernel

def ofIndex (j : Fin 4) : F4 := ⟨Fin.ofNat 2 j.val, Fin.ofNat 2 (j.val/2)⟩
def index (x : F4) : Fin 4 := Fin.ofNat 4 (x.real.val+2*x.imag.val)

theorem ofIndex_index (x : F4) : ofIndex (index x) = x := by
  have pair : ∀ a b : Fin 2, ofIndex (index ⟨a,b⟩) = ⟨a,b⟩ := by decide +kernel
  cases x
  exact pair _ _

theorem index_ofIndex (j : Fin 4) : index (ofIndex j) = j := by
  revert j
  decide +kernel

theorem exists_mul_eq_one_of_ne_zero (x : F4) (nonzero : x ≠ 0) : ∃ a : F4, a*x = 1 := by
  have inv : ∀ i : Fin 4, ofIndex i ≠ 0 → ∃ j : Fin 4, ofIndex j * ofIndex i = 1 := by
    decide +kernel
  obtain ⟨j,h⟩ := inv (index x) (by rwa [ofIndex_index])
  exact ⟨ofIndex j, by simpa only [ofIndex_index] using h⟩

end F4

/-- The two conjugation classes of three-cycles under even permutations. -/
private def orientation (c : Fin 24) : Bool := [10,13,14,17].contains c

private theorem orientation_over (x y : Fin 24) (hx : shape x = .threeCycle) (hy : shape y = .threeCycle) :
    orientation (Permutations.over x y) = orientation x := by
  revert x y hx hy
  decide +kernel

private theorem orientation_undo (x y : Fin 24) (hx : shape x = .threeCycle) (hy : shape y = .threeCycle) :
    orientation (Permutations.undo x y) = orientation x := by
  have inverseShape : ∀ c : Fin 24, shape (Permutations.inverse c) = shape c := by decide +kernel
  exact orientation_over x (Permutations.inverse y) hx ((inverseShape y).trans hy)

/-- An affine right action. -/
def affine (a x y : F4) : F4 := a*x + (1-a)*y

/-- The four-element tetrahedral palette read along a braid. -/
def tetrahedralWord (w : BraidWord n) (v : Nat → F4) : Nat → F4 :=
  paletteWord (affine F4.generator) (affine F4.generatorInverse) w v

private def encode (positive : Bool) (x : F4) : Fin 24 :=
  (if positive then #v[10,13,17,14] else #v[11,12,15,16]).get (F4.index x)

private def decode (positive : Bool) (c : Fin 24) : F4 :=
  F4.ofIndex (((List.finRange 4).find? fun j => encode positive (F4.ofIndex j) == c).getD 0)

private theorem encode_injective (positive : Bool) : Function.Injective (encode positive) := by
  have different : ∀ (b : Bool) (i j : Fin 4),
      encode b (F4.ofIndex i) = encode b (F4.ofIndex j) → i = j := by decide +kernel
  intro x y same
  have codes := different positive (F4.index x) (F4.index y) (by
    simpa only [F4.ofIndex_index] using same)
  simpa only [F4.ofIndex_index] using congrArg F4.ofIndex codes

private theorem encode_decode (c : Fin 24) (three : shape c = .threeCycle) :
    encode (orientation c) (decode (orientation c) c) = c := by
  revert c three
  decide +kernel

private theorem encode_over (positive : Bool) (x y : F4) :
    encode positive (affine F4.generator x y) = Permutations.over (encode positive x) (encode positive y) := by
  have maps : ∀ (b : Bool) (i j : Fin 4),
      encode b (affine F4.generator (F4.ofIndex i) (F4.ofIndex j)) =
        Permutations.over (encode b (F4.ofIndex i)) (encode b (F4.ofIndex j)) := by decide +kernel
  simpa only [F4.ofIndex_index] using maps positive (F4.index x) (F4.index y)

private theorem encode_undo (positive : Bool) (x y : F4) :
    encode positive (affine F4.generatorInverse x y) = Permutations.undo (encode positive x) (encode positive y) := by
  have maps : ∀ (b : Bool) (i j : Fin 4),
      encode b (affine F4.generatorInverse (F4.ofIndex i) (F4.ofIndex j)) =
        Permutations.undo (encode b (F4.ofIndex i)) (encode b (F4.ofIndex j)) := by decide +kernel
  simpa only [F4.ofIndex_index] using maps positive (F4.index x) (F4.index y)

private theorem orientation_constant_of_knot {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (v : Nat → Fin 24) (fixed : ∀ j < n+1, paletteWord Permutations.over Permutations.undo w v j = v j)
    (three : ∀ j < n+1, shape (v j) = .threeCycle) (j : Nat) (inside : j < n+1) :
    orientation (v j) = orientation (v 0) :=
  paletteWord_label_constant_of_knot_on_palette Permutations.over Permutations.undo orientation
    (fun c => shape c = .threeCycle)
    (fun x y hx _ => (Permutations.shape_over x y).trans hx)
    (fun x y hx _ => (Permutations.shape_undo x y).trans hx)
    orientation_over orientation_undo knot v fixed three j inside

/-- A nonconstant fixed coloring specifies two strands with different
colors after the braid closes. -/
def HasNonconstantFixedColoring {α : Type} (over undo : α → α → α) (w : BraidWord n) : Prop :=
  ∃ v : Nat → α, (∀ j < n+1, paletteWord over undo w v j = v j) ∧ ∃ j < n+1, v j ≠ v 0

/-- For a unit-Jones knot, four-symbol permutation certificates are
equivalent to nonconstant fixed colorings in the four-element affine palette. -/
theorem hasPermutationColoring_iff_tetrahedral_of_unitJones {w : BraidWord n}
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    HasNonconstantFixedColoring Permutations.over Permutations.undo w ↔
      HasNonconstantFixedColoring (affine F4.generator) (affine F4.generatorInverse) w := by
  constructor
  · rintro ⟨v,fixed,j,inside,different⟩
    have three := Permutations.threeCycles_of_nonconstant_of_unitJones knot unit v fixed j inside different
    let b := orientation (v 0)
    let u (k : Nat) := decode b (v k)
    have same (k : Nat) (hk : k < n+1) : encode b (u k) = v k := by
      have label : orientation (v k) = b := orientation_constant_of_knot knot v fixed three k hk
      simpa only [u, ← label] using encode_decode (v k) (three k hk)
    have fixedU := fixed_subpalette (affine F4.generator) (affine F4.generatorInverse)
      Permutations.over Permutations.undo (encode b) (encode_injective b) (encode_over b) (encode_undo b)
      w u v same fixed
    refine ⟨u,fixedU,j,inside,fun equal => different ?_⟩
    exact (same j inside).symm.trans ((congrArg (encode b) equal).trans (same 0 (Nat.zero_lt_succ n)))
  · rintro ⟨u,fixed,j,inside,different⟩
    let v := encode false ∘ u
    have maps := paletteWord_map (affine F4.generator) (affine F4.generatorInverse)
      Permutations.over Permutations.undo (encode false) (encode_over false) (encode_undo false) w u
    refine ⟨v,?_,j,inside,fun equal => different (encode_injective false equal)⟩
    intro k hk
    rw [← maps]
    exact congrArg (encode false) (fixed k hk)

private theorem affine_linear (a p q x y u v : F4) :
    affine a (p*x+q*u) (p*y+q*v) = p*affine a x y + q*affine a u v := by
  unfold affine
  grind only

private theorem affine_same (a x : F4) : affine a x x = x := by
  unfold affine
  grind only

private theorem tetrahedralCrossing_linear (sign : Sign) (i : Nat) (p q : F4) (v u : Nat → F4) :
    paletteCrossing (affine F4.generator) (affine F4.generatorInverse) sign i (fun j => p*v j+q*u j) =
      fun j => p*paletteCrossing (affine F4.generator) (affine F4.generatorInverse) sign i v j +
        q*paletteCrossing (affine F4.generator) (affine F4.generatorInverse) sign i u j := by
  funext j
  by_cases left : j = i <;> by_cases right : j = i+1 <;> cases sign <;>
    simp [paletteCrossing, left, right, affine_linear]

theorem tetrahedralWord_linear (w : BraidWord n) (p q : F4) (v u : Nat → F4) :
    tetrahedralWord w (fun j => p*v j+q*u j) =
      fun j => p*tetrahedralWord w v j + q*tetrahedralWord w u j := by
  induction w generalizing v u with
  | nil => rfl
  | cons c w ih =>
    change tetrahedralWord w (paletteCrossing (affine F4.generator) (affine F4.generatorInverse)
      c.sign c.index.val (fun j => p*v j+q*u j)) =
      fun j => p*tetrahedralWord w
        (paletteCrossing (affine F4.generator) (affine F4.generatorInverse) c.sign c.index.val v) j +
        q*tetrahedralWord w
          (paletteCrossing (affine F4.generator) (affine F4.generatorInverse) c.sign c.index.val u) j
    rw [tetrahedralCrossing_linear, ih]

theorem tetrahedralWord_constant (w : BraidWord n) (a : F4) :
    tetrahedralWord w (fun _ => a) = fun _ => a := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change tetrahedralWord w (paletteCrossing (affine F4.generator) (affine F4.generatorInverse)
      c.sign c.index.val (fun _ => a)) = _
    have same : paletteCrossing (affine F4.generator) (affine F4.generatorInverse)
        c.sign c.index.val (fun _ => a) = fun _ => a := by
      funext j
      simp [paletteCrossing, affine_same]
    rw [same, ih]

private theorem hasTetrahedralColoring_iff_normalized (w : BraidWord n) :
    HasNonconstantFixedColoring (affine F4.generator) (affine F4.generatorInverse) w ↔
      ∃ v : Nat → F4, v 0 = 0 ∧ (∀ j < n+1, tetrahedralWord w v j = v j) ∧
        ∃ j < n+1, v j = 1 := by
  constructor
  · rintro ⟨v,fixed,j,inside,different⟩
    have nonzero : v j-v 0 ≠ 0 := by
      intro same
      exact different (by grind only)
    obtain ⟨a,inv⟩ := F4.exists_mul_eq_one_of_ne_zero _ nonzero
    let u (k : Nat) := a*v k + (-a)*v 0
    refine ⟨u,?_,?_,j,inside,?_⟩
    · dsimp only [u]
      grind only
    · intro k hk
      have linear := congrFun (tetrahedralWord_linear w a (-a) v (fun _ => v 0)) k
      change tetrahedralWord w u k = _
      rw [linear, tetrahedralWord_constant, show tetrahedralWord w v k = v k from fixed k hk]
    · dsimp only [u]
      grind only
  · rintro ⟨v,base,fixed,j,inside,one⟩
    exact ⟨v,fixed,j,inside,by rw [one,base]; decide +kernel⟩

private def basis (k j : Nat) : F4 := if j = k then 1 else 0

/-- The matrix of tetrahedral color transport, built by propagating the
coordinate vectors. -/
def tetrahedralMatrix (w : BraidWord n) (i j : Nat) : F4 :=
    tetrahedralWord w (basis j) i

private theorem tetrahedralWord_sumOver (w : BraidWord n) (indices : List Nat) (v : Nat → Nat → F4) :
    tetrahedralWord w (fun j => sumOver indices (fun k => v k j)) =
      fun j => sumOver indices (fun k => tetrahedralWord w (v k) j) := by
  induction indices with
  | nil => exact tetrahedralWord_constant w 0
  | cons k ks ih =>
    change tetrahedralWord w (fun j => v k j + sumOver ks (fun a => v a j)) =
      fun j => tetrahedralWord w (v k) j + sumOver ks (fun a => tetrahedralWord w (v a) j)
    have linear := tetrahedralWord_linear w 1 1 (v k) (fun j => sumOver ks (fun a => v a j))
    simp only [Semiring.one_mul] at linear
    rw [linear, ih]

private theorem tetrahedralWord_scale (w : BraidWord n) (p : F4) (v : Nat → F4) :
    tetrahedralWord w (fun j => p*v j) = fun j => p*tetrahedralWord w v j := by
  simpa only [Semiring.zero_mul, Semiring.add_zero] using tetrahedralWord_linear w p 0 v v

private theorem expand_basis (n : Nat) (v : Nat → F4) (j : Nat) (inside : j < n+1) :
    sumOver (List.range (n+1)) (fun k => v k*basis k j) = v j := by
  have term (k : Nat) : v k*basis k j = if k = j then v k else 0 := by
    by_cases same : k = j
    · subst k
      simp [basis, Semiring.mul_one]
    · simp [basis, Ne.symm same, same, Semiring.mul_zero]
  simp only [term, sumOver_single v j _ List.nodup_range, List.mem_range.mpr inside, ite_true]

theorem tetrahedralMatrix_apply (w : BraidWord n) (v : Nat → F4) (i : Nat) (inside : i < n+1) :
    tetrahedralWord w v i = sumOver (List.range (n+1)) (fun j => tetrahedralMatrix w i j*v j) := by
  calc
    tetrahedralWord w v i =
        tetrahedralWord w (fun k => sumOver (List.range (n+1)) (fun j => v j * basis j k)) i := by
      apply paletteWord_congr _ _ _ _ _ _ i inside
      intro j hj
      exact (expand_basis n v j hj).symm
    _ = _ := by
      simp only [tetrahedralWord_sumOver, tetrahedralWord_scale, tetrahedralMatrix]
      simp only [CommSemiring.mul_comm]

/-- A solution of the based fixed-color equations. The first coordinate
is zero, and one coordinate is one. -/
def HasBasedTetrahedralSolution (w : BraidWord n) : Prop :=
  ∃ v : Nat → F4, v 0 = 0 ∧ (∃ j < n+1, v j = 1) ∧
    ∀ i < n+1, sumOver (List.range (n+1)) (fun j => (tetrahedralMatrix w i j-basis j i)*v j) = 0

private theorem sumOver_sub (indices : List Nat) (f g : Nat → F4) :
    sumOver indices (fun j => f j-g j) = sumOver indices f - sumOver indices g := by
  have expand : (fun j => f j-g j) = fun j => f j+g j*(-1) := by
    funext j
    grind only
  rw [expand, sumOver_add, sumOver_mul]
  grind only

/-- A strand color is fixed exactly when its row of the based system vanishes. -/
theorem tetrahedralWord_fixed_iff_equation (w : BraidWord n) (v : Nat → F4)
    (i : Nat) (inside : i < n+1) :
    tetrahedralWord w v i = v i ↔
      sumOver (List.range (n+1)) (fun j => (tetrahedralMatrix w i j-basis j i)*v j) = 0 := by
  have subtract (j : Nat) : (tetrahedralMatrix w i j-basis j i)*v j =
      tetrahedralMatrix w i j*v j - v j*basis j i := by grind only
  simp only [subtract, sumOver_sub, ← tetrahedralMatrix_apply w v i inside, expand_basis n v i inside]
  constructor <;> intro h <;> grind only

/-- A four-symbol permutation certificate for a unit-Jones knot exists
exactly when the based tetrahedral linear system has a solution. -/
theorem hasPermutationColoring_iff_basedTetrahedralSolution_of_unitJones {w : BraidWord n}
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    HasNonconstantFixedColoring Permutations.over Permutations.undo w ↔ HasBasedTetrahedralSolution w := by
  rw [hasPermutationColoring_iff_tetrahedral_of_unitJones knot unit, hasTetrahedralColoring_iff_normalized]
  constructor
  · rintro ⟨v,base,fixed,nonconstant⟩
    exact ⟨v,base,nonconstant,fun i hi => (tetrahedralWord_fixed_iff_equation w v i hi).mp (fixed i hi)⟩
  · rintro ⟨v,base,nonconstant,system⟩
    exact ⟨v,base,fun i hi => (tetrahedralWord_fixed_iff_equation w v i hi).mpr (system i hi),nonconstant⟩

/-- The bordered determinant of tetrahedral color transport. -/
def borderedTetrahedralDeterminant (w : BraidWord n) : F4 :=
  minor ((List.range (n+1)).map (borderedRows F4 (tetrahedralMatrix w))) (List.range (n+1))

/-- A solution of the based tetrahedral system forces its bordered
determinant to vanish. -/
theorem borderedTetrahedralDeterminant_eq_zero_of_basedSolution {w : BraidWord n}
    (solution : HasBasedTetrahedralSolution w) : borderedTetrahedralDeterminant w = 0 := by
  obtain ⟨v,base,⟨j,inside,one⟩,system⟩ := solution
  let indices := List.range (n+1)
  let rows := indices.map (borderedRows F4 (tetrahedralMatrix w))
  have kernel (r : Row F4) (mem : r ∈ rows) : sumOver indices (fun k => r k*v k) = 0 := by
    obtain ⟨i,inIndices,rfl⟩ := List.mem_map.mp mem
    have bound := List.mem_range.mp inIndices
    by_cases marked : i = 0
    · subst i
      simp only [borderedRows, ite_true]
      rw [← tetrahedralMatrix_apply w v 0 bound]
      exact ((tetrahedralWord_fixed_iff_equation w v 0 bound).mpr (system 0 bound)).trans base
    · rw [borderedRows, ite_eq_right marked]
      change sumOver indices (fun k => (tetrahedralMatrix w i k-identityRows F4 i k)*v k) = 0
      simpa only [basis, identityRows, eq_comm (a := i)] using system i bound
  have product := minor_mul_coordinate_eq_zero_of_kernel rows indices List.nodup_range
    v kernel j (List.mem_range.mpr inside)
  change minor rows indices = 0
  simpa only [one, Semiring.mul_one] using product

/-- The tetrahedral determinant is a necessary vanishing test for a
four-symbol permutation certificate of a unit-Jones knot. -/
theorem borderedTetrahedralDeterminant_eq_zero_of_permutationColoring {w : BraidWord n}
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (color : HasNonconstantFixedColoring Permutations.over Permutations.undo w) :
    borderedTetrahedralDeterminant w = 0 :=
  borderedTetrahedralDeterminant_eq_zero_of_basedSolution
    ((hasPermutationColoring_iff_basedTetrahedralSolution_of_unitJones knot unit).mp color)

private def extendColors (v : Fin (n+1) → F4) (j : Nat) : F4 :=
  if h : j < n+1 then v ⟨j,h⟩ else 0

/-- Check a proposed normalized coloring by propagating its strand colors. -/
def checkBasedTetrahedral (w : BraidWord n) (v : Fin (n+1) → F4) : Bool :=
  decide (v 0 = 0 ∧ (∃ j, v j = 1) ∧ ∀ j, tetrahedralWord w (extendColors v) j.val = v j)

/-- The finite certificate checker accepts exactly the normalized
solutions of the based linear system. -/
theorem hasBasedTetrahedralSolution_iff_check (w : BraidWord n) :
    HasBasedTetrahedralSolution w ↔ ∃ v, checkBasedTetrahedral w v = true := by
  constructor
  · rintro ⟨v,base,⟨j,inside,one⟩,system⟩
    let restricted (k : Fin (n+1)) := v k.val
    have same (k : Nat) (bound : k < n+1) : extendColors restricted k = v k := by
      simp [extendColors, restricted, bound]
    refine ⟨restricted,decide_eq_true ⟨base,⟨⟨j,inside⟩,one⟩,?_⟩⟩
    intro k
    change tetrahedralWord w (extendColors restricted) k.val = v k.val
    have congr := paletteWord_congr (affine F4.generator) (affine F4.generatorInverse)
      w (extendColors restricted) v same k.val k.isLt
    exact congr.trans ((tetrahedralWord_fixed_iff_equation w v k.val k.isLt).mpr (system k.val k.isLt))
  · rintro ⟨v,h⟩
    have check := _root_.of_decide_eq_true h
    obtain ⟨base,⟨j,one⟩,fixed⟩ := check
    have same (k : Fin (n+1)) : extendColors v k.val = v k := by
      simp [extendColors, k.isLt]
    refine ⟨extendColors v,(same 0).trans base,⟨j.val,j.isLt,(same j).trans one⟩,?_⟩
    intro k inside
    exact (tetrahedralWord_fixed_iff_equation w (extendColors v) k inside).mp
      ((fixed ⟨k,inside⟩).trans (same ⟨k,inside⟩).symm)

/-- A unit-Jones knot has a nonconstant four-symbol permutation coloring
exactly when the tetrahedral checker accepts a finite certificate. -/
theorem hasPermutationColoring_iff_checkBasedTetrahedral_of_unitJones {w : BraidWord n}
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    HasNonconstantFixedColoring Permutations.over Permutations.undo w ↔
      ∃ v, checkBasedTetrahedral w v = true :=
  (hasPermutationColoring_iff_basedTetrahedralSolution_of_unitJones knot unit).trans
    (hasBasedTetrahedralSolution_iff_check w)

end Jones.TemperleyLiebZero.Tensor.FourSymbols
