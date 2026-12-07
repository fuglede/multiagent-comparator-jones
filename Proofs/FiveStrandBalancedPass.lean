import Proofs.FiveStrandSignedPassDetection
import Proofs.BraidMirror
import Proofs.JonesRowReversal

/-!
# Balanced signings of the four ascending five-strand passes

Each generator has two positive and two negative crossings. Its six
possible sign columns are encoded by a value in `Fin 6`.
-/

namespace Jones.FiveStrandBalancedPass

open BraidOrderSymmetry HorizontalReflection

abbrev Codes := Vector (Fin 6) 4

def pattern (s : Fin 6) : Nat := (#v[3,5,6,9,10,12] : Vector Nat 6).get s

def positive (x : Codes) (column row : Fin 4) : Bool := (pattern (x.get column)).testBit row.val

private def sign (positive : Bool) : Sign := if positive then .positive else .negative

/-- Here the sign function takes the generator index first and the pass index second. -/
def signedWord (signs : Fin 4 → Fin 4 → Bool) : BraidWord 4 :=
  (List.finRange 4).flatMap fun j => (List.finRange 4).map fun i => ⟨i, sign (signs i j)⟩

def row (x : Codes) (j : Fin 4) : BraidWord 4 :=
  (List.finRange 4).map fun i => ⟨i, sign (positive x i j)⟩

def word (x : Codes) : BraidWord 4 := row x 0 ++ row x 1 ++ row x 2 ++ row x 3

theorem word_eq_signedWord (x : Codes) : word x = signedWord (positive x) := by
  simp only [word, signedWord, row, List.append_assoc]
  rfl

@[simp] theorem word_indices (x : Codes) : (word x).map Crossing.index = FiveStrandSignedPass.indexOrder := by
  simp only [word, row, List.map_append, List.map_map, Function.comp_def, List.map_id',
    FiveStrandSignedPass.indexOrder, List.append_assoc]
  rfl

theorem isKnot (x : Codes) : IsKnot ⟨4,word x⟩ := by
  change componentCount ((word x).map fun c => (c.index,Routing.crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount, word_indices]
  decide +kernel

private theorem finFourCases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide +kernel

theorem positive_count (x : Codes) (i : Fin 4) :
    (List.finRange 4).countP (positive x i) = 2 := by
  have counts : ∀ s : Fin 6,
      (List.finRange 4).countP (fun j => (pattern s).testBit j.val) = 2 := by
    decide +kernel
  exact counts (x.get i)

/-- Every sign function with two positive crossings per generator has a column encoding. -/
theorem exists_codes_of_balanced (signs : Fin 4 → Fin 4 → Bool)
    (balanced : ∀ i, (List.finRange 4).countP (signs i) = 2) :
    ∃ x : Codes, positive x = signs := by
  have encode : ∀ a b c d : Bool, [a,b,c,d].countP id = 2 → ∃ s : Fin 6,
      (pattern s).testBit 0 = a ∧ (pattern s).testBit 1 = b ∧
      (pattern s).testBit 2 = c ∧ (pattern s).testBit 3 = d := by decide +kernel
  have column (i : Fin 4) : ∃ s : Fin 6, ∀ j : Fin 4, (pattern s).testBit j.val = signs i j := by
    have count : [signs i 0, signs i 1, signs i 2, signs i 3].countP id = 2 := balanced i
    obtain ⟨s,a,b,c,d⟩ := encode _ _ _ _ count
    refine ⟨s,fun j => ?_⟩
    rcases finFourCases j with rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
    · exact d
  refine ⟨Vector.ofFn (fun i => Classical.choose (column i)), ?_⟩
  funext i j
  change (pattern (Vector.ofFn (fun k => Classical.choose (column k)))[i.val]).testBit j.val = _
  rw [Vector.getElem_ofFn]
  exact Classical.choose_spec (column i) j

private def shift (s : Fin 6) : Fin 6 := (#v[3,4,0,5,1,2] : Vector (Fin 6) 6).get s

private def reverseTime (s : Fin 6) : Fin 6 := (#v[5,4,2,3,1,0] : Vector (Fin 6) 6).get s

def turn (x : Codes) : Codes := x.map shift

def mirror (x : Codes) : Codes := x.map Fin.rev

def reflect (x : Codes) : Codes := Vector.ofFn fun i => reverseTime (x.get i.rev)

private theorem row_turn (x : Codes) (j : Fin 4) : row (turn x) j = row x (j+1) := by
  have bits : ∀ (s : Fin 6) (k : Fin 4),
      (pattern (shift s)).testBit k.val = (pattern s).testBit ((k+1 : Fin 4).val) := by
    decide +kernel
  apply List.map_congr_left
  intro i _
  change (⟨i, sign ((pattern (x.map shift)[i.val]).testBit j.val)⟩ : Crossing 4) = _
  rw [Vector.getElem_map, bits]
  rfl

theorem markov_turn (x : Codes) : MarkovEquivalent ⟨4,word x⟩ ⟨4,word (turn x)⟩ := by
  simpa only [word, row_turn, List.append_assoc, show (0 : Fin 4) + 1 = 1 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (3 : Fin 4) + 1 = 0 from rfl] using
    MarkovEquivalent.step (MarkovStep.cycle (row x 0) (row x 1 ++ row x 2 ++ row x 3))

private theorem row_mirror (x : Codes) (j : Fin 4) : row (mirror x) j = (row x j).map Crossing.mirror := by
  have bits : ∀ (s : Fin 6) (k : Fin 4),
      (pattern s.rev).testBit k.val = !(pattern s).testBit k.val := by decide +kernel
  simp only [row, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  change (⟨i, sign ((pattern (x.map Fin.rev)[i.val]).testBit j.val)⟩ : Crossing 4) = _
  rw [Vector.getElem_map, bits]
  change (⟨i, sign (!(positive x i j))⟩ : Crossing 4) = ⟨i,(sign (positive x i j)).flip⟩
  cases positive x i j <;> rfl

theorem braid_mirror (x : Codes) : (⟨4,word x⟩ : Braid).mirror = ⟨4,word (mirror x)⟩ := by
  simp only [Braid.mirror, word, row_mirror, List.map_append]

private theorem row_reverse_reflect (x : Codes) (j : Fin 4) :
    (row x j).reverse.map reflectCrossing = row (reflect x) j.rev := by
  have reorder : (List.finRange 4).reverse = (List.finRange 4).map Fin.rev := by decide +kernel
  have bits : ∀ (s : Fin 6) (k : Fin 4),
      (pattern (reverseTime s)).testBit k.rev.val = (pattern s).testBit k.val := by decide +kernel
  simp only [row, ← List.map_reverse, reorder, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  change (⟨i.rev.rev, sign (positive x i.rev j)⟩ : Crossing 4) =
    ⟨i,sign ((pattern (Vector.ofFn (fun k : Fin 4 => reverseTime (x.get k.rev)))[i.val]).testBit j.rev.val)⟩
  rw [Vector.getElem_ofFn, bits, Fin.rev_rev]
  rfl

theorem braid_reflect (x : Codes) : reverseReflect ⟨4,word x⟩ = ⟨4,word (reflect x)⟩ := by
  simp only [reverseReflect, word, List.reverse_append, List.map_append, row_reverse_reflect,
    List.append_assoc, show (0 : Fin 4).rev = 3 from rfl, show (1 : Fin 4).rev = 2 from rfl,
    show (2 : Fin 4).rev = 1 from rfl, show (3 : Fin 4).rev = 0 from rfl]

/-- The unit-Jones detection assertion for an encoded balanced word. -/
def Detects (x : Codes) : Prop := jonesCoefficient ⟨4,word x⟩ = oneCoefficient → IsUnknot ⟨4,word x⟩

theorem detects_of_turn {x : Codes} (detects : Detects (turn x)) : Detects x := by
  intro unit
  exact (markov_turn x).trans (detects ((jonesCoefficient_markov (markov_turn x)).symm.trans unit))

theorem detects_of_mirror {x : Codes} (detects : Detects (mirror x)) : Detects x := by
  intro unit
  apply (isUnknot_mirror_iff ⟨4,word x⟩).mp
  rw [braid_mirror]
  apply detects
  rw [← braid_mirror]
  funext e
  rw [show jonesCoefficient (Braid.mirror ⟨4,word x⟩) e = jonesCoefficient ⟨4,word x⟩ (-e)
    from ThreeStrand.jonesCoefficient_mirror _ _, unit]
  simp [oneCoefficient]

theorem detects_of_reflect {x : Codes} (detects : Detects (reflect x)) : Detects x := by
  intro unit
  apply (isUnknot_reverseReflect_iff ⟨4,word x⟩).mp
  rw [braid_reflect]
  apply detects
  rw [← braid_reflect]
  change jonesCoefficient ⟨4,(word x).reverse.map reflectCrossing⟩ = _
  rw [jonesCoefficient_reflect]
  exact (jonesCoefficient_reverseWord ⟨4,word x⟩).trans unit

def encode (x : Codes) : Nat :=
  216*(x.get 0).val + 36*(x.get 1).val + 6*(x.get 2).val + (x.get 3).val

def decode (n : Nat) : Codes := Vector.ofFn fun i => Fin.ofNat 6 (n / 6^(3-i.val))

theorem encode_lt (x : Codes) : encode x < 1296 := by
  have a := (x.get 0).isLt
  have b := (x.get 1).isLt
  have c := (x.get 2).isLt
  have d := (x.get 3).isLt
  unfold encode
  omega

@[simp] theorem decode_encode (x : Codes) : decode (encode x) = x := by
  have a := (x.get 0).isLt
  have b := (x.get 1).isLt
  have c := (x.get 2).isLt
  have d := (x.get 3).isLt
  apply Vector.ext
  intro i hi
  change (decode (encode x)).get ⟨i,hi⟩ = x.get ⟨i,hi⟩
  rcases finFourCases ⟨i,hi⟩ with same | same | same | same
  · rw [same]
    apply Fin.ext
    change (encode x / 216) % 6 = (x.get 0).val
    unfold encode
    omega
  · rw [same]
    apply Fin.ext
    change (encode x / 36) % 6 = (x.get 1).val
    unfold encode
    omega
  · rw [same]
    apply Fin.ext
    change (encode x / 6) % 6 = (x.get 2).val
    unfold encode
    omega
  · rw [same]
    apply Fin.ext
    change (encode x / 1) % 6 = (x.get 3).val
    unfold encode
    omega

private def rotations (x : Codes) : List Codes := [x,turn x,turn (turn x),turn (turn (turn x))]

/-- Cyclic rotation, mirroring, and simultaneous row and gap reflection preserve detection. -/
def orbit (x : Codes) : List Codes :=
  rotations x ++ rotations (mirror x) ++ rotations (reflect x) ++ rotations (mirror (reflect x))

private theorem detects_turn_iff (x : Codes) : Detects (turn x) ↔ Detects x := by
  refine ⟨detects_of_turn,fun detects unit => ?_⟩
  exact (markov_turn x).symm.trans (detects ((jonesCoefficient_markov (markov_turn x)).trans unit))

private theorem detects_mirror_iff (x : Codes) : Detects (mirror x) ↔ Detects x := by
  refine ⟨detects_of_mirror,fun detects => ?_⟩
  have twice : mirror (mirror x) = x := by
    apply Vector.ext
    intro i hi
    simp [mirror, Vector.getElem_map, Fin.rev_rev]
  exact detects_of_mirror (x := mirror x) (twice.symm ▸ detects)

private theorem detects_reflect_iff (x : Codes) : Detects (reflect x) ↔ Detects x := by
  refine ⟨detects_of_reflect,fun detects => ?_⟩
  have twice : reflect (reflect x) = x := by
    have reverseTime_twice (s : Fin 6) : reverseTime (reverseTime s) = s := by
      revert s
      decide +kernel
    apply Vector.ext
    intro i hi
    change (reflect (reflect x)).get ⟨i,hi⟩ = x.get ⟨i,hi⟩
    have entry (y : Codes) (j : Fin 4) : (reflect y).get j = reverseTime (y.get j.rev) :=
      Vector.getElem_ofFn ..
    rw [entry, entry, reverseTime_twice, Fin.rev_rev]
  exact detects_of_reflect (x := reflect x) (twice.symm ▸ detects)

private theorem detects_iff_of_rotations {x y : Codes} (member : y ∈ rotations x) :
    Detects y ↔ Detects x := by
  simp only [rotations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rfl
  · exact detects_turn_iff x
  · exact (detects_turn_iff (turn x)).trans (detects_turn_iff x)
  · exact (detects_turn_iff (turn (turn x))).trans ((detects_turn_iff (turn x)).trans (detects_turn_iff x))

theorem detects_iff_of_orbit {x y : Codes} (member : y ∈ orbit x) : Detects y ↔ Detects x := by
  simp only [orbit, List.mem_append] at member
  rcases member with ((rotated | mirrored) | reflected) | both
  · exact detects_iff_of_rotations rotated
  · exact (detects_iff_of_rotations mirrored).trans (detects_mirror_iff x)
  · exact (detects_iff_of_rotations reflected).trans (detects_reflect_iff x)
  · exact (detects_iff_of_rotations both).trans ((detects_mirror_iff (reflect x)).trans (detects_reflect_iff x))

/-- With no alternating column, the last two passes flip the signs of the first two. -/
def isOppositePassFamily (x : Codes) : Bool :=
  (List.finRange 4).all fun i => x.get i != 1 && x.get i != 4

private def maskOfBits (a b c d : Bool) : Fin 16 := Fin.ofNat 16
  ((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0))

private def rowMask (x : Codes) (j : Fin 4) : Fin 16 :=
  maskOfBits (positive x 0 j) (positive x 1 j) (positive x 2 j) (positive x 3 j)

private theorem row_eq_pass (x : Codes) (j : Fin 4) : row x j = FiveStrandSignedPass.pass (rowMask x j) := by
  have bits : ∀ a b c d : Bool, ∀ i : Fin 4,
      (maskOfBits a b c d).val.testBit i.val = (#v[a,b,c,d] : Vector Bool 4).get i := by
    decide +kernel
  apply List.map_congr_left
  intro i _
  change (⟨i, sign (positive x i j)⟩ : Crossing 4) = ⟨i,sign ((rowMask x j).val.testBit i.val)⟩
  rw [rowMask,bits]
  rcases finFourCases i with rfl | rfl | rfl | rfl <;> rfl

private theorem row_eq_flipped (x : Codes) {j k : Fin 4}
    (flipped : ∀ i, positive x i j = !(positive x i k)) : row x j = (row x k).map Crossing.mirror := by
  simp only [row, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [flipped i]
  cases positive x i k <;> rfl

theorem detects_of_oppositePassFamily {x : Codes} (old : isOppositePassFamily x = true) : Detects x := by
  have opposite : ∀ s : Fin 6, s ≠ 1 → s ≠ 4 →
      (pattern s).testBit 2 = !(pattern s).testBit 0 ∧
      (pattern s).testBit 3 = !(pattern s).testBit 1 := by decide +kernel
  have columns (i : Fin 4) := List.all_eq_true.mp old i (List.mem_finRange i)
  have flips (i : Fin 4) : positive x i 2 = !(positive x i 0) ∧
      positive x i 3 = !(positive x i 1) := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (columns i)
    exact opposite (x.get i) (bne_iff_ne.mp a) (bne_iff_ne.mp b)
  have form : word x = FiveStrandSignedPass.word (rowMask x 0) (rowMask x 1) := by
    rw [word, row_eq_flipped x (fun i => (flips i).1), row_eq_flipped x (fun i => (flips i).2),
      row_eq_pass x 0, row_eq_pass x 1, FiveStrandSignedPass.word_eq_signFlips]
    rfl
  unfold Detects
  rw [form]
  exact FiveStrandSignedPass.detects _ _

end Jones.FiveStrandBalancedPass
