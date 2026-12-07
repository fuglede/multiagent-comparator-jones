import Proofs.BarNatanSaddleComparison
import Proofs.BarNatanConcreteDifferential
import Proofs.BarNatanCubeBasis
import Proofs.KhovanovLinearizedCube

/-! Lift the saddle comparison to the whole reduced braid cube. -/

namespace Jones.Khovanov.BarNatanConjugation

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents Linearization Pivot
open BarNatanSaddleComparison
open BarNatanBasisChange (changeCube changeResolution changeCube_involutive)
open BarNatanConcreteSaddles

variable {n : Nat} {w : BraidWord n}

private abbrev coeff := BarNatanBasisChange.coefficient

/-- The basis of a fixed cube resolution, as enhanced states of the whole cube. -/
def fiber (w : BraidWord n) (bits : Fin w.length → Bool) : List (State w) :=
  (labelings (closedComponents (rows w bits))).attach.map fun l => ⟨bits, l.val, l.property⟩

@[simp] theorem mem_fiber {bits : Fin w.length → Bool} {s : State w} :
    s ∈ fiber w bits ↔ s.bits = bits := by
  constructor
  · intro hm
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
    rfl
  · intro h
    subst bits
    exact List.mem_map.mpr ⟨⟨s.labels,s.valid⟩,List.mem_attach _ _,rfl⟩

private theorem attach_values (ls : List α) : ls.attach.map Subtype.val = ls :=
  (List.attach_map_val (f := id) (l := ls)).trans (List.map_id _)

theorem fiber_nodup (bits : Fin w.length → Bool) : (fiber w bits).Nodup := by
  have hn : ((labelings (closedComponents (rows w bits))).attach.map Subtype.val).Nodup := by
    rw [attach_values]
    exact labelings_nodup _
  apply List.pairwise_map.mpr
  refine (List.pairwise_map.mp hn).imp ?_
  intro a b ne eq
  exact ne (congrArg State.labels eq)

private theorem sum_map' (xs : List α) (g : α → β) (f : β → Bool) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs <;> simp_all

theorem sum_fiber (bits : Fin w.length → Bool) (f : Labeling → Bool) :
    sum (fiber w bits) (fun s => f s.labels) = sum (labelings (closedComponents (rows w bits))) f := by
  rw [fiber, sum_map', ← sum_map' _ Subtype.val f, attach_values]

/-- The tensor change of basis acting on a vector of the concrete cube. -/
def transform (v : Vector (State w)) (t : State w) : Bool :=
  sum (fiber w t.bits) (fun s => v s && coeff s.labels t.labels)

theorem changeCube_eq_transform (v : Vector (State w)) : changeCube v = transform v := by
  funext t
  rw [changeCube, changeResolution, transform, fiber, sum_map']

/-- A basis vector contributes its tensor coefficient within its resolution. -/
theorem changeCube_basis_at {s t : State w} (bits : s.bits = t.bits) :
    changeCube (basis s) t = coeff s.labels t.labels := by
  rw [changeCube_eq_transform, transform]
  have compare (m : State w) : basis s m = (s == m) := by
    apply Bool.eq_iff_iff.mpr
    simp [basis]
  simp only [compare]
  exact sum_delta _ (fiber_nodup t.bits) s (mem_fiber.mpr bits) (fun m => coeff m.labels t.labels)

/-- The crossing code of the predecessor obtained by lowering index `i`. -/
def lower {m : Nat} (bits : Fin m → Bool) (i j : Fin m) : Bool :=
  if j = i then false else bits j

@[simp] theorem lower_same {m : Nat} (bits : Fin m → Bool) (i : Fin m) :
    lower bits i i = false := by simp [lower]

private theorem raise_lower {m : Nat} {bits : Fin m → Bool} {i : Fin m} (h : bits i = true) :
    raise (lower bits i) i = bits := by
  funext j
  by_cases eq : j = i
  · simp [eq, h]
  · simp [lower, raise_other _ eq, eq]

private theorem lower_raise {m : Nat} {bits : Fin m → Bool} {i : Fin m} (h : bits i = false) :
    lower (raise bits i) i = bits := by
  funext j
  by_cases eq : j = i
  · simp [eq, h]
  · simp [lower, raise_other _ eq, eq]

private theorem predecessor_bits (t : State w) (i : Fin w.length)
    (free : BarNatanColoring.free w t.color i = true) :
    (BarNatan.setState t i false).bits = lower t.bits i := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [BarNatan.setState_bits_at _ _ _ free, lower_same]
  · rw [BarNatan.setState_bits_other _ _ hj, lower, ite_eq_right hj]

private theorem free_of_predecessor {s t : State w} {i : Fin w.length}
    (enabled : t.bits i = true) (hBits : s.bits = lower t.bits i) (hColor : s.color = t.color) :
    BarNatanColoring.free w t.color i = true := by
  have input := ((BarNatanColoring.coloring_iff_rows w s.bits s.color).mp s.colored).2 i
  have output := ((BarNatanColoring.coloring_iff_rows w t.bits t.color).mp t.colored).2 i
  rw [hBits,hColor,lower_same] at input
  rw [enabled] at output
  exact Bool.and_eq_true_iff.mpr ⟨input,output⟩

private noncomputable def colorMatch (s t : State w) : Bool := by
  classical
  exact decide (s.color = t.color)

private theorem differential_coordinate (v : Vector (State w)) (t : State w) (i : Fin w.length)
    (enabled : t.bits i = true) :
    (BarNatan.downFlag t i && v (BarNatan.setState t i false)) =
      sum (fiber w (lower t.bits i)) (fun s => colorMatch s t && v s) := by
  classical
  by_cases free : BarNatanColoring.free w t.color i = true
  · let target := BarNatan.setState t i false
    have hb := predecessor_bits t i free
    have hc := BarNatan.setState_color t i false
    simp only [BarNatan.downFlag, enabled, free, Bool.true_and]
    rw [← sum_delta _ (fiber_nodup _) target (mem_fiber.mpr hb) v]
    apply sum_congr
    intro s hm
    have test : colorMatch s t = (target == s) := by
      apply Bool.eq_iff_iff.mpr
      simp only [colorMatch, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h => State.ext_by_bits_color (hb.trans (mem_fiber.mp hm).symm) (hc.trans h.symm),
        fun h => (congrArg State.color h).symm.trans hc⟩
    rw [test]
  · have off : BarNatanColoring.free w t.color i = false := Bool.eq_false_iff.mpr free
    simp only [BarNatan.downFlag, off, Bool.and_false, Bool.false_and]
    symm
    rw [← sum_false (fiber w (lower t.bits i))]
    apply sum_congr
    intro s hm
    have ne : s.color ≠ t.color := fun h => free (free_of_predecessor enabled (mem_fiber.mp hm) h)
    simp [colorMatch, ne]

private theorem cube_sandwich (s t : State w) (bits₁ bits₂ : Fin w.length → Bool) :
    sum (fiber w bits₂) (fun m => sum (fiber w bits₁) (fun l =>
      colorMatch l m && coeff s.labels l.labels && coeff m.labels t.labels)) =
      sandwich (rows w bits₁) (rows w bits₂) s.labels t.labels := by
  classical
  unfold sandwich
  change sum (fiber w bits₂) (fun m => sum (fiber w bits₁) (fun l =>
    decide (vertexColor l.labels = vertexColor m.labels) && coeff s.labels l.labels && coeff m.labels t.labels)) = _
  rw [← sum_fiber bits₂ (fun m => sum (labelings (closedComponents (rows w bits₁))) (fun l =>
    decide (vertexColor l = vertexColor m) && coeff s.labels l && coeff m t.labels))]
  apply sum_congr
  intro m _
  exact sum_fiber bits₁ (fun l =>
    decide (vertexColor l = vertexColor m.labels) && coeff s.labels l && coeff m.labels t.labels)

private theorem sum_matrix (xs : List α) (ys : List β) (zs : List γ)
    (v : γ → Bool) (C : γ → β → Bool) (D : β → α → Bool) (U : α → Bool) :
    sum xs (fun a => (sum ys (fun b => D b a && sum zs (fun s => v s && C s b))) && U a) =
      sum zs (fun s => v s && sum xs (fun a => sum ys (fun b => D b a && C s b && U a))) := by
  calc
    _ = sum xs (fun a => sum ys (fun b => sum zs (fun s => (D b a && (v s && C s b)) && U a))) := by
      apply sum_congr
      intro a _
      rw [← sum_and_right]
      apply sum_congr
      intro b _
      rw [← sum_and_left, ← sum_and_right]
    _ = sum zs (fun s => sum xs (fun a => sum ys (fun b => (D b a && (v s && C s b)) && U a))) := by
      have swap (a : α) := sum_swap ys zs (fun b s => (D b a && (v s && C s b)) && U a)
      rw [sum_congr (fun a _ => swap a), sum_swap]
    _ = _ := by
      apply sum_congr
      intro s _
      rw [← sum_and_left]
      apply sum_congr
      intro a _
      rw [← sum_and_left]
      exact sum_congr (fun b _ => by simp only [Bool.and_assoc, Bool.and_left_comm (D b a)])

/-- The full conjugated differential is a sum over cube crossings, each
weighted by the corresponding saddle matrix product. -/
theorem transform_differential_transform (v : Vector (State w)) (t : State w) :
    transform (BarNatan.differential (transform v)) t =
      sum (List.finRange w.length) (fun i => if t.bits i then
        sum (fiber w (lower t.bits i)) (fun s =>
          v s && sandwich (rows w s.bits) (rows w t.bits) s.labels t.labels) else false) := by
  change sum (fiber w t.bits) (fun m => BarNatan.differential (transform v) m && coeff m.labels t.labels) = _
  simp only [BarNatan.differential, ← sum_and_right]
  rw [sum_swap]
  apply sum_congr
  intro i _
  by_cases enabled : t.bits i = true
  · rw [ite_eq_left enabled]
    have edge (m : State w) (hm : m ∈ fiber w t.bits) :
        (BarNatan.downFlag m i && transform v (BarNatan.setState m i false)) =
          sum (fiber w (lower t.bits i)) (fun s => colorMatch s m && transform v s) := by
      have hb := mem_fiber.mp hm
      have h := differential_coordinate (transform v) m i (hb ▸ enabled)
      simpa only [hb] using h
    have changeSummand (m : State w) (hm : m ∈ fiber w t.bits) :
        ((BarNatan.downFlag m i && transform v (BarNatan.setState m i false)) && coeff m.labels t.labels) =
        ((sum (fiber w (lower t.bits i)) (fun l => colorMatch l m &&
          sum (fiber w (lower t.bits i)) (fun s => v s && coeff s.labels l.labels))) && coeff m.labels t.labels) := by
      rw [edge m hm]
      congr 1
      apply sum_congr
      intro l hl
      unfold transform
      rw [mem_fiber.mp hl]
    rw [sum_congr changeSummand, sum_matrix]
    apply sum_congr
    intro s hs
    rw [cube_sandwich, mem_fiber.mp hs]
  · rw [ite_eq_right enabled, ← sum_false (fiber w t.bits)]
    apply sum_congr
    intro m hm
    have off : m.bits i = false := by rw [mem_fiber.mp hm]; exact Bool.eq_false_iff.mpr enabled
    simp [BarNatan.downFlag, off]

theorem sum_states_at (bits : Fin w.length → Bool) (f : State w → Bool) :
    letI := Classical.propDecidable
    sum (states w) (fun s => decide (s.bits = bits) && f s) = sum (fiber w bits) f := by
  classical
  rw [states_eq_flatMap]
  change sum ((BraidCubeStates.bitVectors w.length).flatMap (fiber w)) _ = _
  rw [sum_flatMap, ← sum_delta _ (BraidCubeStates.bitVectors_nodup _) bits
    (BraidCubeStates.mem_bitVectors _ _) (fun b => sum (fiber w b) f)]
  apply sum_congr
  intro b _
  rw [← sum_and_left]
  apply sum_congr
  intro s hm
  have cmp : decide (s.bits = bits) = (bits == b) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, beq_iff_eq, mem_fiber.mp hm]
    exact eq_comm
  rw [cmp]

private theorem sandwich_eq_deformed (i : Fin w.length) (s t : State w)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    sandwich (rows w s.bits) (rows w t.bits) s.labels t.labels =
      localCoefficient deformedRule i s t := by
  have r : orientedRows w t.bits = (orientedRows w s.bits).set i.val
      ((atCrossing w s.bits i).1, !(atCrossing w s.bits i).2) := by
    rw [raised]
    exact BraidCubeDifferential.rows_raise w s.bits i enabled
  have after : rows w t.bits = ((orientedRows w s.bits).set i.val
      ((atCrossing w s.bits i).1, !(atCrossing w s.bits i).2)).map SmoothingOrientation.toRouting :=
    congrArg (List.map SmoothingOrientation.toRouting) r
  have valid : t.labels ∈ labelings (closedComponents (((orientedRows w s.bits).set i.val
      ((atCrossing w s.bits i).1, !(atCrossing w s.bits i).2)).map SmoothingOrientation.toRouting)) :=
    after ▸ t.valid
  rw [after]
  have compare := sandwich_eq_conjugated _ (rowAt_spec w s.bits i) s.valid valid
  exact compare.trans (conjugated_eq _ (rowAt_spec w s.bits i) s.valid valid)

private theorem deformed_at (v : Vector (State w)) (i : Fin w.length) (t : State w)
    (enabled : t.bits i = true) :
    (sum (states w) (fun s => v s && edgeCoefficient deformedRule i s t)) =
      sum (fiber w (lower t.bits i)) (fun s =>
        v s && sandwich (rows w s.bits) (rows w t.bits) s.labels t.labels) := by
  classical
  rw [← sum_states_at]
  apply sum_congr
  intro s _
  by_cases hb : s.bits = lower t.bits i
  · have off : s.bits i = false := by rw [hb, lower_same]
    have raised : t.bits = raise s.bits i := by rw [hb, raise_lower enabled]
    have edge : edgeCoefficient deformedRule i s t = localCoefficient deformedRule i s t := by
      apply Bool.eq_iff_iff.mpr
      simp [edgeCoefficient_iff, off, raised]
    rw [edge, ← sandwich_eq_deformed i s t off raised]
    simp [hb]
  · have edge : edgeCoefficient deformedRule i s t = false := by
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨off, raised, _⟩ := (edgeCoefficient_iff deformedRule i s t).mp h
      exact hb (by rw [raised, lower_raise off])
    simp [hb, edge]

/-- The change of circle basis intertwines the concrete monomial
differential with the idempotent differential used for the contraction. -/
theorem conjugates_differential (v : Vector (State w)) :
    changeCube (BarNatan.differential (changeCube v)) = extendWith deformedRule v := by
  rw [changeCube_eq_transform, changeCube_eq_transform]
  funext t
  rw [transform_differential_transform]
  unfold extendWith
  rw [sum_swap]
  apply sum_congr
  intro i _
  by_cases up : t.bits i = true
  · rw [ite_eq_left up, deformed_at v i t up]
  · rw [ite_eq_right up, ← sum_false (states w)]
    apply sum_congr
    intro s _
    have zero : edgeCoefficient deformedRule i s t = false := by
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨_, raised, _⟩ := (edgeCoefficient_iff deformedRule i s t).mp h
      exact up (by rw [raised, raise_same])
    simp [zero]

/-- The conjugated differential is the existing reduced Khovanov
differential plus the correction that raises quantum degree by two. -/
theorem conjugated_eq_ordinary_add_correction (v : Vector (State w)) :
    changeCube (BarNatan.differential (changeCube v)) =
      add ((LinearizedCube.complex w).d v) (extendWith correctionRule v) := by
  rw [conjugates_differential, extendWith_deformed]
  rfl

theorem intertwines_differential (v : Vector (State w)) :
    changeCube (extendWith deformedRule v) = BarNatan.differential (changeCube v) := by
  rw [← conjugates_differential, changeCube_involutive]

end Jones.Khovanov.BarNatanConjugation
