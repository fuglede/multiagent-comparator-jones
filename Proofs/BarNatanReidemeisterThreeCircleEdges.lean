import Proofs.BarNatanReidemeisterThreeStates
import Proofs.BarNatanReidemeisterThreeDiagonal

/-! The three local differential edges involving the interior circle. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree.SectorState

open Classical ConcreteCube ResolutionComponents
open ReidemeisterThreeSmoothing (Side Sector circles)

variable {n : Nat} {i j : Fin n} {w : BraidWord n}
variable (adjacent : i.val+1 = j.val) (side : Side)

private theorem word_height_eq (side : Side) : (word i j side w).length = 3+w.length := by
  change w.length+3 = 3+w.length
  omega

private theorem basis_eq {word : BraidWord n} (u : State word) :
    @Pivot.basis _ (fun a b => Classical.propDecidable (a = b)) u = Pivot.basis u :=
  congrArg (fun dec => @Pivot.basis _ dec u) (Subsingleton.elim _ _)

private theorem move_circle_agree (m : OrdinaryMatch side .first side t)
    {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits) (label : Bool) :
    (∀ x ∈ closedVertices n (word i j side w).length, x.1 = 0 ∨ 3 ≤ x.1 →
      (move adjacent m u).val.color x = (withCircle adjacent side v label).val.color x) ↔ u = v := by
  constructor
  · intro equality
    apply ext_exterior adjacent rfl tail
    intro x hx exterior
    exact (move_exterior adjacent m u hx exterior).symm.trans
      ((equality x hx exterior).trans (withCircle_exterior adjacent side v label hx exterior))
  · rintro rfl x hx exterior
    exact (move_exterior adjacent m u hx exterior).trans (withCircle_exterior adjacent side u label hx exterior).symm

/-- The first split has exactly one nonzero entry among the two circle labels
over the same ordinary coloring, selected by the color of the bottom cap. -/
theorem first_split_entry {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits)
    (label : Bool) :
    BarNatan.differential (Pivot.basis u.val) (withCircle adjacent side v label).val = true ↔
      u = v ∧ label = u.val.color (3,i.val + (ReidemeisterThreeSmoothing.firstGap side).val) := by
  let target := withCircle adjacent side v label
  have targetBits : target.val.bits = withPrefix .outer u.suffixBits := by
    rw [← target.rebuild, show target.suffixBits = v.suffixBits from withCircle_suffixBits .., tail]
  have entry := local_entry i j adjacent side w .firstOuter u.suffixBits u.rebuild.symm targetBits
  rw [← word_height_eq (i := i) (j := j) (w := w) side] at entry
  simp only [ReidemeisterThreeSmoothing.Arrow.tie, Option.toList_some, List.mem_singleton,
    forall_eq, ReidemeisterThreeSmoothing.circleSideColor, ReidemeisterThreeSmoothing.Arrow.target,
    ite_true, Function.comp_apply] at entry
  change _ ↔ _ ∧ circleLabel side target =
    u.val.color (3,i.val + (ReidemeisterThreeSmoothing.firstGap side).val) at entry
  rw [show circleLabel side target = label from withCircle_label adjacent side v label] at entry
  change BarNatan.differential (Pivot.basis u.val) target.val = true ↔ _
  rw [basis_eq u.val] at entry
  refine entry.trans ?_
  constructor
  · rintro ⟨outside, extra⟩
    refine ⟨ext_exterior adjacent rfl tail ?_, extra⟩
    intro x hx exterior
    exact (outside x hx exterior).trans (withCircle_exterior adjacent side v label hx exterior)
  · rintro ⟨rfl, extra⟩
    exact ⟨fun x hx exterior => (withCircle_exterior adjacent side u label hx exterior).symm, extra⟩

theorem firstLastMatch : OrdinaryMatch side .first side .last :=
  ⟨by cases side <;> rfl, rfl, rfl⟩

theorem firstAllMatch : OrdinaryMatch side .first side .all :=
  ⟨by cases side <;> rfl, rfl, rfl⟩

/-- The second split reads the top cap to select a circle label. -/
theorem last_split_entry {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits)
    (label : Bool) :
    BarNatan.differential (Pivot.basis (move adjacent (firstLastMatch side) u).val)
      (withCircle adjacent side v label).val = true ↔
      u = v ∧ label = (move adjacent (firstLastMatch side) u).val.color
        (0,i.val + (ReidemeisterThreeSmoothing.firstGap side).val) := by
  let source := move adjacent (firstLastMatch side) u
  let target := withCircle adjacent side v label
  have sourceBits : source.val.bits = withPrefix .last u.suffixBits :=
    source.rebuild.symm.trans (congrArg (withPrefix .last) (move_suffixBits ..))
  have targetBits : target.val.bits = withPrefix .outer u.suffixBits := by
    rw [← target.rebuild, show target.suffixBits = v.suffixBits from withCircle_suffixBits .., tail]
  have entry := local_entry i j adjacent side w .lastOuter u.suffixBits sourceBits targetBits
  rw [← word_height_eq (i := i) (j := j) (w := w) side] at entry
  simp only [ReidemeisterThreeSmoothing.Arrow.tie, Option.toList_some, List.mem_singleton,
    forall_eq, ReidemeisterThreeSmoothing.circleSideColor, ReidemeisterThreeSmoothing.Arrow.target,
    ite_true, Function.comp_apply] at entry
  change _ ↔ _ ∧ circleLabel side target =
    source.val.color (0,i.val + (ReidemeisterThreeSmoothing.firstGap side).val) at entry
  rw [show circleLabel side target = label from withCircle_label adjacent side v label, basis_eq source.val] at entry
  exact entry.trans (and_congr (move_circle_agree adjacent side (firstLastMatch side) tail label) Iff.rfl)

/-- The merge is incident to the ordinary through strand. -/
theorem circle_merge_entry {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits)
    (label : Bool) :
    BarNatan.differential (Pivot.basis (withCircle adjacent side u label).val)
      (move adjacent (firstAllMatch side) v).val = true ↔
      u = v ∧ label = (withCircle adjacent side u label).val.color
        (0,i.val + if side = .aba then 2 else 0) := by
  let source := withCircle adjacent side u label
  let target := move adjacent (firstAllMatch side) v
  have sourceBits : source.val.bits = withPrefix .outer u.suffixBits :=
    source.rebuild.symm.trans (congrArg (withPrefix .outer) (withCircle_suffixBits ..))
  have targetBits : target.val.bits = withPrefix .all u.suffixBits := by
    rw [← target.rebuild, show target.suffixBits = v.suffixBits from move_suffixBits .., tail]
  have entry := local_entry i j adjacent side w .outerAll u.suffixBits sourceBits targetBits
  rw [← word_height_eq (i := i) (j := j) (w := w) side] at entry
  simp only [ReidemeisterThreeSmoothing.Arrow.tie, Option.toList_some, List.mem_singleton,
    forall_eq, ReidemeisterThreeSmoothing.circleSideColor, ReidemeisterThreeSmoothing.Arrow.target,
    Function.comp_apply] at entry
  change _ ↔ _ ∧ circleLabel side source =
    source.val.color (0,i.val + if side = .aba then 2 else 0) at entry
  rw [show circleLabel side source = label from withCircle_label adjacent side u label, basis_eq source.val] at entry
  refine entry.trans (and_congr ?_ Iff.rfl)
  let cmp := move_circle_agree adjacent side (firstAllMatch side) tail.symm label
  exact ⟨fun h => (cmp.mp fun x hx hx' => (h x hx hx').symm).symm,
    fun eq x hx hx' => (cmp.mpr eq.symm x hx hx').symm⟩

private theorem xor_select {p : Prop} [Decidable p] (c f t : Bool)
    (falseCase : f = true ↔ p ∧ false = c) (trueCase : t = true ↔ p ∧ true = c) :
    (f ^^ t) = decide p := by
  by_cases hp : p <;> cases c <;> cases f <;> cases t <;> simp_all

/-- The X output of either split is the identity on the ordinary labels.
The X coefficient is the sum of the two idempotent output coefficients. -/
theorem first_split_X {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits) :
    (BarNatan.differential (Pivot.basis u.val) (withCircle adjacent side v false).val ^^
      BarNatan.differential (Pivot.basis u.val) (withCircle adjacent side v true).val) =
        decide (u = v) :=
  xor_select _ _ _ (first_split_entry adjacent side tail false) (first_split_entry adjacent side tail true)

theorem last_split_X {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits) :
    (BarNatan.differential (Pivot.basis (move adjacent (firstLastMatch side) u).val)
        (withCircle adjacent side v false).val ^^
      BarNatan.differential (Pivot.basis (move adjacent (firstLastMatch side) u).val)
        (withCircle adjacent side v true).val) = decide (u = v) :=
  xor_select _ _ _ (last_split_entry adjacent side tail false) (last_split_entry adjacent side tail true)

/-- The merge on the inserted monomial 1 is the identity on ordinary labels.
The 1 input is the sum of the two idempotent inputs. -/
theorem circle_merge_one {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits) :
    (BarNatan.differential (Pivot.basis (withCircle adjacent side u false).val)
        (move adjacent (firstAllMatch side) v).val ^^
      BarNatan.differential (Pivot.basis (withCircle adjacent side u true).val)
        (move adjacent (firstAllMatch side) v).val) = decide (u = v) := by
  have point : (0,i.val + if side = .aba then 2 else 0) ∈ closedVertices n (word i j side w).length := by
    refine mem_closedVertices.mpr ⟨Nat.zero_le _,?_⟩
    have jBound := j.isLt
    cases side <;> simp <;> omega
  have read (label : Bool) : (withCircle adjacent side u label).val.color
      (0,i.val + if side = .aba then 2 else 0) = u.val.color (0,i.val + if side = .aba then 2 else 0) :=
    withCircle_exterior adjacent side u label point (.inl rfl)
  apply xor_select (u.val.color (0,i.val + if side = .aba then 2 else 0))
  · simpa only [read] using circle_merge_entry adjacent side tail false
  · simpa only [read] using circle_merge_entry adjacent side tail true

end Jones.Khovanov.BarNatanReidemeisterThree.SectorState
