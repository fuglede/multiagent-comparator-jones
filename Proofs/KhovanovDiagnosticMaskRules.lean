import Proofs.KhovanovDiagnostics
import Proofs.FourTailFaces

namespace Jones.Khovanov.Diagnostics

def copyLabels (pairs : List (Nat × Nat)) (mask : Nat) (init : Nat := 0) : Nat :=
  pairs.foldl (fun acc (i, j) => if mask.testBit i then acc ||| (1 <<< j) else acc) init

private theorem bit_of_flag (target j : Nat) : (1 <<< target).testBit j = (target == j) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem testBit_with_flag (mask i j : Nat) :
    (mask ||| (1 <<< i)).testBit j = (mask.testBit j || i == j) := by
  rw [Nat.testBit_or, bit_of_flag]

private theorem copy_testBit (pairs : List (Nat × Nat)) (mask j init : Nat) :
    (copyLabels pairs mask init).testBit j =
      (init.testBit j || pairs.any fun (source, target) => target == j && mask.testBit source) := by
  induction pairs generalizing init with
  | nil => simp [copyLabels]
  | cons p rest ih =>
    obtain ⟨source,target⟩ := p
    have step : copyLabels ((source,target) :: rest) mask init =
        copyLabels rest mask (if mask.testBit source then init ||| (1 <<< target) else init) := rfl
    rw [step, ih]
    cases hs : mask.testBit source <;>
      simp [hs, testBit_with_flag, Bool.or_assoc, -Nat.testBit_shiftLeft, -Nat.testBit_or]

/-- At each index the copied bit is the OR of the unchanged source labels
assigned to that index. -/
theorem copied_from_unchanged (pairs : List (Nat × Nat)) (mask j : Nat) :
    (copyLabels pairs mask).testBit j = true ↔
      ∃ source, (source,j) ∈ pairs ∧ mask.testBit source = true := by
  rw [copy_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨⟨source,target⟩,hp,h⟩
    obtain ⟨eq,hb⟩ := Bool.and_eq_true_iff.mp h
    have same : target = j := beq_iff_eq.mp eq
    exact ⟨source,same ▸ hp,hb⟩
  · rintro ⟨source,hp,hb⟩
    exact ⟨(source,j),hp,by simp [hb]⟩

private theorem copied_fresh (pairs : List (Nat × Nat)) (mask j : Nat)
    (fresh : ∀ pair ∈ pairs, pair.2 ≠ j) :
    (copyLabels pairs mask).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,_⟩ := (copied_from_unchanged pairs mask j).mp h
  exact fresh (s,j) hs rfl

/-- The mask code implements the Frobenius merge on the target bit,
with all other bits copied from the unchanged correspondence. -/
private theorem applySaddle_merge_iff (pairs : List (Nat × Nat)) (a b j mask out : Nat)
    (fresh : ∀ pair ∈ pairs, pair.2 ≠ j) :
    out ∈ applySaddle ⟨pairs,.merge a b j⟩ mask ↔
      (mask.testBit a && mask.testBit b) = false ∧
        out.testBit j = (mask.testBit a || mask.testBit b) ∧
        ∀ k, k ≠ j → out.testBit k = (copyLabels pairs mask).testBit k := by
  let kept := copyLabels pairs mask
  have noBit := copied_fresh pairs mask j fresh
  have shape (m : Nat) (bit : Bool) (atBit : m.testBit j = bit)
      (rest : ∀ k, k ≠ j → m.testBit k = kept.testBit k) :
      out = m ↔ out.testBit j = bit ∧ ∀ k, k ≠ j → out.testBit k = kept.testBit k := by
    constructor
    · rintro rfl
      exact ⟨atBit,rest⟩
    · rintro ⟨atOut,restOut⟩
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases he : k = j
      · subst k
        exact atOut.trans atBit.symm
      · exact (restOut k he).trans (rest k he).symm
  have one : (kept ||| (1 <<< j)).testBit j = true := by simp [testBit_with_flag, -Nat.testBit_shiftLeft, -Nat.testBit_or]
  have restOne (k : Nat) (hne : k ≠ j) : (kept ||| (1 <<< j)).testBit k = kept.testBit k := by
    simp [testBit_with_flag, Ne.symm hne, -Nat.testBit_shiftLeft, -Nat.testBit_or]
  change out ∈ (match mask.testBit a, mask.testBit b with
    | true, true => []
    | false, false => [kept]
    | _, _ => [kept ||| (1 <<< j)]) ↔ _
  cases ha : mask.testBit a <;> cases hb : mask.testBit b <;>
    simp [shape kept false noBit (fun _ _ => rfl), shape _ true one restOne, kept]

/-- Each split output mask corresponds to exactly one label term of
comultiplication when the two target bits are distinct and fresh. -/
private theorem applySaddle_split_iff (pairs : List (Nat × Nat)) (i a b mask out : Nat)
    (distinct : a ≠ b) (freshA : ∀ pair ∈ pairs, pair.2 ≠ a)
    (freshB : ∀ pair ∈ pairs, pair.2 ≠ b) :
    out ∈ applySaddle ⟨pairs,.split i a b⟩ mask ↔
      (if mask.testBit i then out.testBit a && out.testBit b
        else out.testBit a != out.testBit b) = true ∧
      ∀ k, k ≠ a → k ≠ b → out.testBit k = (copyLabels pairs mask).testBit k := by
  let kept := copyLabels pairs mask
  let atA := kept ||| (1 <<< a)
  let atB := kept ||| (1 <<< b)
  let both := atA ||| (1 <<< b)
  have noA : kept.testBit a = false := copied_fresh pairs mask a freshA
  have noB : kept.testBit b = false := copied_fresh pairs mask b freshB
  have shape (m : Nat) (x y : Bool) (onA : m.testBit a = x) (onB : m.testBit b = y)
      (rest : ∀ k, k ≠ a → k ≠ b → m.testBit k = kept.testBit k) :
      out = m ↔ (out.testBit a = x ∧ out.testBit b = y) ∧
        ∀ k, k ≠ a → k ≠ b → out.testBit k = kept.testBit k := by
    constructor
    · rintro rfl
      exact ⟨⟨onA,onB⟩,rest⟩
    · rintro ⟨⟨ha,hb⟩,hout⟩
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases ka : k = a
      · subst k
        exact ha.trans onA.symm
      · by_cases kb : k = b
        · subst k
          exact hb.trans onB.symm
        · exact (hout k ka kb).trans (rest k ka kb).symm
  have shapeA := shape atA true false (by simp [atA,testBit_with_flag, -Nat.testBit_shiftLeft, -Nat.testBit_or])
    (by simp [atA,testBit_with_flag, distinct, noB, -Nat.testBit_shiftLeft, -Nat.testBit_or])
    (by intro k ha hb; simp [atA,testBit_with_flag, Ne.symm ha, -Nat.testBit_shiftLeft, -Nat.testBit_or])
  have shapeB := shape atB false true (by simp [atB,testBit_with_flag, Ne.symm distinct, noA, -Nat.testBit_shiftLeft, -Nat.testBit_or])
    (by simp [atB,testBit_with_flag, -Nat.testBit_shiftLeft, -Nat.testBit_or])
    (by intro k ha hb; simp [atB,testBit_with_flag, Ne.symm hb, -Nat.testBit_shiftLeft, -Nat.testBit_or])
  have shapeBoth := shape both true true (by simp [both,atA,testBit_with_flag, -Nat.testBit_shiftLeft, -Nat.testBit_or])
    (by simp [both,testBit_with_flag, -Nat.testBit_shiftLeft, -Nat.testBit_or])
    (by
      intro k ha hb
      have ha' : (a == k) = false := Bool.eq_false_iff.mpr (fun h => ha (beq_iff_eq.mp h).symm)
      have hb' : (b == k) = false := Bool.eq_false_iff.mpr (fun h => hb (beq_iff_eq.mp h).symm)
      simp only [both,atA,testBit_with_flag,ha',hb',Bool.or_false])
  change out ∈ (if mask.testBit i then [both] else [atA,atB]) ↔ _
  cases hi : mask.testBit i <;> cases ha : out.testBit a <;> cases hb : out.testBit b <;>
    simp [shapeA,shapeB,shapeBoth,ha,hb,kept]

open FourTailFaces

/-- With one unchanged source at this target index, the copied bit is
the label of that source. -/
theorem copied_of_unique (pairs : List (Nat × Nat)) (mask i j : Nat)
    (pair : (i,j) ∈ pairs) (unique : ∀ k, (k,j) ∈ pairs → k = i) :
    (copyLabels pairs mask).testBit j = mask.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [copied_from_unchanged]
  constructor
  · rintro ⟨k,hk,hbit⟩
    exact unique k hk ▸ hbit
  · intro hib
    exact ⟨i,pair,hib⟩

theorem applySaddle_merge_rule (pairs : List (Nat × Nat)) (a b j mask out : Nat)
    (fresh : ∀ pair ∈ pairs, pair.2 ≠ j) :
    out ∈ applySaddle ⟨pairs,.merge a b j⟩ mask ↔
      saddleRule false (mask.testBit a) (mask.testBit b) (out.testBit j) (out.testBit j) = true ∧
        ∀ k, k ≠ j → out.testBit k = (copyLabels pairs mask).testBit k := by
  rw [applySaddle_merge_iff _ _ _ _ _ _ fresh, ← and_assoc]
  have localRule (x y z : Bool) : saddleRule false x y z z = true ↔
      (x && y) = false ∧ z = (x || y) := by
    cases x <;> cases y <;> cases z <;> decide
  rw [localRule]

theorem applySaddle_split_rule (pairs : List (Nat × Nat)) (i a b mask out : Nat)
    (distinct : a ≠ b) (freshA : ∀ pair ∈ pairs, pair.2 ≠ a)
    (freshB : ∀ pair ∈ pairs, pair.2 ≠ b) :
    out ∈ applySaddle ⟨pairs,.split i a b⟩ mask ↔
      saddleRule true (mask.testBit i) (mask.testBit i) (out.testBit a) (out.testBit b) = true ∧
        ∀ k, k ≠ a → k ≠ b → out.testBit k = (copyLabels pairs mask).testBit k := by
  rw [applySaddle_split_iff _ _ _ _ _ _ distinct freshA freshB]
  rfl

theorem applySaddle_split_nodup (pairs : List (Nat × Nat)) (i a b mask : Nat)
    (distinct : a ≠ b) (freshA : ∀ pair ∈ pairs, pair.2 ≠ a) :
    (applySaddle ⟨pairs,.split i a b⟩ mask).Nodup := by
  let kept := copyLabels pairs mask
  change (if mask.testBit i then [kept ||| (1 <<< a) ||| (1 <<< b)]
    else [kept ||| (1 <<< a),kept ||| (1 <<< b)]).Nodup
  cases mask.testBit i
  · have ne : kept ||| (1 <<< a) ≠ kept ||| (1 <<< b) := by
      intro eq
      have same := congrArg (fun x : Nat => x.testBit a) eq
      have noA : kept.testBit a = false := copied_fresh pairs mask a freshA
      have neFlag : (b == a) = false := Bool.eq_false_iff.mpr
        (fun h => distinct (beq_iff_eq.mp h).symm)
      simp only [testBit_with_flag, noA, beq_self_eq_true, neFlag, Bool.false_or,
        Bool.true_eq_false] at same
    simp [ne]
  · simp

end Jones.Khovanov.Diagnostics
