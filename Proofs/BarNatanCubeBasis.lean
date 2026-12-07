import Proofs.BarNatanBasisChange
import Proofs.KhovanovConcreteCube

/-!
# Resolution-wise change of basis on the full braid cube

The transformation uses the tensor matrix on each list of circles and
leaves the smoothing coordinates fixed.
-/

namespace Jones.Khovanov.BarNatanBasisChange

open ComponentGraph ResolutionComponents ChainBasis ConcreteCube Pivot
open Linearization (sum sum_swap sum_and_left sum_and_right sum_congr sum_coefficient)

theorem sum_labeling_attach (cs : Components) (f : Labeling → Bool) :
    sum (labelings cs).attach (fun l => f l.val) = sum (labelings cs) f := by
  rw [← Linearization.sum_map]
  simp only [show (labelings cs).attach.map Subtype.val = labelings cs from
    (List.attach_map_val (f := id) (l := labelings cs)).trans (List.map_id _)]

/-- Change basis within one smoothing, retaining the reduced marked label. -/
def changeResolution (cs : Components) (v : Vector {l // l ∈ labelings cs}) :
    Vector {l // l ∈ labelings cs} := fun target =>
  sum (labelings cs).attach fun source => v source && coefficient source.val target.val

theorem changeResolution_involutive (cs : Components) (v : Vector {l // l ∈ labelings cs}) :
    changeResolution cs (changeResolution cs v) = v := by
  funext target
  let ls := (labelings cs).attach
  have nd : ls.Nodup := by
    have ndLabels : (ls.map Subtype.val).Nodup := by
      rw [show ls.map Subtype.val = labelings cs from
        (List.attach_map_val (f := id) (l := labelings cs)).trans (List.map_id _)]
      exact labelings_nodup cs
    exact (List.pairwise_map.mp ndLabels).imp fun ne eq => ne (congrArg Subtype.val eq)
  change (sum ls fun m => (sum ls fun s => v s && coefficient s.val m.val) &&
    coefficient m.val target.val) = v target
  calc
    _ = sum ls (fun m => sum ls (fun s =>
        (v s && coefficient s.val m.val) && coefficient m.val target.val)) := by
      apply sum_congr
      intro m _
      rw [sum_and_right]
    _ = sum ls (fun s => v s && (s.val == target.val)) := by
      rw [sum_swap]
      apply sum_congr
      intro s _
      simp only [Bool.and_assoc, sum_and_left]
      dsimp only [ls]
      rw [sum_labeling_attach cs (fun m => coefficient s.val m && coefficient m target.val),
        coefficient_squared cs s.property target.property]
    _ = sum ls (fun s => Linearization.coefficient [target] s && v s) := by
      apply sum_congr
      intro s _
      apply Bool.eq_iff_iff.mpr
      simp only [Linearization.coefficient, Linearization.sum_cons, Linearization.sum_nil,
        Bool.xor_false, Bool.and_eq_true, beq_iff_eq, Subtype.ext_iff]
      grind
    _ = v target := by
      rw [sum_coefficient ls nd (List.mem_attach _)]
      simp

/-- The change of circle basis on braid cochains. -/
def changeCube {word : BraidWord n} (v : Vector (State word)) : Vector (State word) := fun t =>
  changeResolution (closedComponents (rows word t.bits))
    (fun s => v ⟨t.bits, s.val, s.property⟩) ⟨t.labels, t.valid⟩

theorem changeCube_involutive {word : BraidWord n} (v : Vector (State word)) :
    changeCube (changeCube v) = v := by
  funext t
  obtain ⟨bits, labels, valid⟩ := t
  exact congrFun (changeResolution_involutive (closedComponents (rows word bits))
    (fun s => v ⟨bits, s.val, s.property⟩)) ⟨labels, valid⟩

theorem changeCube_add {word : BraidWord n} (u v : Vector (State word)) :
    changeCube (add u v) = add (changeCube u) (changeCube v) := by
  funext t
  simp only [changeCube, changeResolution, add, Bool.and_xor_distrib_right, Linearization.sum_xor]

@[simp] theorem changeCube_zero (word : BraidWord n) :
    changeCube (zero : Vector (State word)) = zero := by
  funext t
  simp [changeCube, changeResolution, zero]

end Jones.Khovanov.BarNatanBasisChange
