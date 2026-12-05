import Proofs.FiveStrandExteriorTable

/-! The minors of a four-column matrix give its exterior action. A
column transvection acts on these minors by the elementary cup operator.
-/

namespace Jones.BoundaryMatchingTransfer.Strands5.Exterior

abbrev FourMatrix := Fin 4 → Fin 4 → Int

private def subset (s : Fin 16) : List (Fin 4) :=
  match s.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [0,1]
  | 4 => [2]
  | 5 => [0,2]
  | 6 => [1,2]
  | 7 => [0,1,2]
  | 8 => [3]
  | 9 => [0,3]
  | 10 => [1,3]
  | 11 => [0,1,3]
  | 12 => [2,3]
  | 13 => [0,2,3]
  | 14 => [1,2,3]
  | _ => [0,1,2,3]

private def detTwo (a : FourMatrix) (r s i j : Fin 4) : Int :=
  a r i * a s j - a r j * a s i

private def detThree (a : FourMatrix) (r s t i j k : Fin 4) : Int :=
  a r i * detTwo a s t j k - a r j * detTwo a s t i k + a r k * detTwo a s t i j

private def detFour (a : FourMatrix) (r s t u i j k l : Fin 4) : Int :=
  a r i * detThree a s t u j k l - a r j * detThree a s t u i k l +
    a r k * detThree a s t u i j l - a r l * detThree a s t u i j k

private def minor (a : FourMatrix) : List (Fin 4) → List (Fin 4) → Int
  | [], [] => 1
  | [r], [i] => a r i
  | [r,s], [i,j] => detTwo a r s i j
  | [r,s,t], [i,j,k] => detThree a r s t i j k
  | [r,s,t,u], [i,j,k,l] => detFour a r s t u i j k l
  | _, _ => 0

def compound (a : FourMatrix) : Matrix := fun r s => minor a (subset r) (subset s)

def columnStep (a : FourMatrix) (i : Fin 4) (t : Int) : FourMatrix := fun r j =>
  if j.val + 1 = i.val then a r j - t * a r i
  else if j.val = i.val + 1 then a r j + t * a r i
  else a r j

@[local simp] private theorem val4_0 : (0 : Fin 4).val = 0 := rfl
@[local simp] private theorem val4_1 : (1 : Fin 4).val = 1 := rfl
@[local simp] private theorem val4_2 : (2 : Fin 4).val = 2 := rfl
@[local simp] private theorem val4_3 : (3 : Fin 4).val = 3 := rfl
@[local simp] private theorem val16_0 : (0 : Fin 16).val = 0 := rfl
@[local simp] private theorem val16_1 : (1 : Fin 16).val = 1 := rfl
@[local simp] private theorem val16_2 : (2 : Fin 16).val = 2 := rfl
@[local simp] private theorem val16_3 : (3 : Fin 16).val = 3 := rfl
@[local simp] private theorem val16_4 : (4 : Fin 16).val = 4 := rfl
@[local simp] private theorem val16_5 : (5 : Fin 16).val = 5 := rfl
@[local simp] private theorem val16_6 : (6 : Fin 16).val = 6 := rfl
@[local simp] private theorem val16_7 : (7 : Fin 16).val = 7 := rfl
@[local simp] private theorem val16_8 : (8 : Fin 16).val = 8 := rfl
@[local simp] private theorem val16_9 : (9 : Fin 16).val = 9 := rfl
@[local simp] private theorem val16_10 : (10 : Fin 16).val = 10 := rfl
@[local simp] private theorem val16_11 : (11 : Fin 16).val = 11 := rfl
@[local simp] private theorem val16_12 : (12 : Fin 16).val = 12 := rfl
@[local simp] private theorem val16_13 : (13 : Fin 16).val = 13 := rfl
@[local simp] private theorem val16_14 : (14 : Fin 16).val = 14 := rfl
@[local simp] private theorem val16_15 : (15 : Fin 16).val = 15 := rfl

private theorem index_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have size := i.isLt
  simp only [← Fin.val_inj]
  omega

private theorem mask_cases (s : Fin 16) :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
    s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by
  have size := s.isLt
  simp only [← Fin.val_inj]
  omega

set_option maxHeartbeats 1500000 in
private theorem minor_columnStep (a : FourMatrix) (i : Fin 4) (t : Int) (s : Fin 16)
    (rows : List (Fin 4)) :
    4 * minor (columnStep a i t) rows (subset s) =
      4 * minor a rows (subset s) +
        t * cup (fun _ c => minor a rows (subset c)) i 0 s := by
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    rcases mask_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases rows with _ | ⟨r, _ | ⟨s, _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩⟩⟩ <;>
      simp (config := { decide := true }) [cup,subset,replaceBit,minor,columnStep,detTwo,detThree,detFour] <;> grind only

/-- Adding signed multiples of the selected column to its neighbors
induces the cup action on the matrix of exterior minors. -/
theorem compound_columnStep (a : FourMatrix) (i : Fin 4) (t : Int) (r s : Fin 16) :
    4 * compound (columnStep a i t) r s =
      4 * compound a r s + t * cup (compound a) i r s := by
  exact minor_columnStep a i t s (subset r)

def identityFour : FourMatrix := fun r s => if r = s then 1 else 0

def determinantDifference (a : FourMatrix) : Int :=
  detFour (fun r s => identityFour r s - a r s) 0 1 2 3 0 1 2 3

theorem compound_identityFour : compound identityFour = identity := by
  have check : (List.finRange 16).all (fun r => (List.finRange 16).all
    (fun s => decide (compound identityFour r s = identity r s))) = true := by decide +kernel
  funext r s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check _ (List.mem_finRange r)) _
    (List.mem_finRange s))

/-- The supertrace of the compound matrix is the determinant of one
minus the underlying four-column matrix. -/
theorem supertrace_compound (a : FourMatrix) :
    supertrace (compound a) = determinantDifference a := by
  unfold supertrace
  rw [show List.finRange 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl]
  simp (config := {decide := true}) [compound,subset,minor,determinantDifference,identityFour,
    detTwo,detThree,detFour]
  <;> grind only

end Jones.BoundaryMatchingTransfer.Strands5.Exterior
