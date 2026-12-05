import Proofs.BraidSaddleConnectivity
import Proofs.BraidFaceLabels

/-!
# Quantum weight and reduction at one braid saddle

The Frobenius coefficient rule lowers the sum of the label weights by
one. Raising the smoothing coordinate contributes the compensating
quantum shift. The label X at a marked vertex is preserved by each term.
-/

namespace Jones.Khovanov.BraidSaddleConnectivity

open SmoothingOrientation ResolutionComponents ComponentGraph CutPermutation
open ResolutionLabelDegree BraidFaceQuotient FourTailFaces

/-- This counts both the marked and the unmarked circles. Reduced degree
adds one to compensate for the marked X. -/
def circleWeight (rows : List (SmoothRow n)) (labels : Vertex → Bool) : Int :=
  totalWeight (closedComponents (rows.map toRouting)) labels

private theorem circleWeight_eq (rows : List (SmoothRow n)) (v : List Vertex)
    (hv : v = closedVertices n rows.length) (labels : Vertex → Bool) :
    circleWeight rows labels = totalWeight (componentsOf v (graph rows)) labels := by
  rw [hv]
  simp only [circleWeight, closedComponents, componentsOf, graph, List.length_map]

private theorem merge_weight {x y u v : Bool} (rule : saddleRule false x y u v = true) :
    labelWeight u + 1 = labelWeight x + labelWeight y := by
  cases x <;> cases y <;> cases u <;> simp_all [saddleRule, labelWeight]

private theorem split_weight {x y u v : Bool} (rule : saddleRule true x y u v = true) :
    labelWeight u + labelWeight v + 1 = labelWeight x := by
  cases x <;> cases u <;> cases v <;> simp_all [saddleRule, labelWeight]

private theorem merge_mark {x y u v : Bool} (rule : saddleRule false x y u v = true)
    (mark : x = true ∨ y = true) : u = true := by
  cases x <;> cases y <;> cases u <;> simp_all [saddleRule]

private theorem split_mark {x y u v : Bool} (rule : saddleRule true x y u v = true)
    (mark : x = true) : u = true ∧ v = true := by
  simpa [saddleRule, mark] using rule

private theorem joined_from_a (b : Bridge) {x : Vertex} (h : b.Affected x) :
    Connected b.joined b.a x :=
  h.elim b.lift (fun hb => b.connected_join.trans (b.lift hb))

/-- The nonzero terms of an arbitrary braid saddle lower the label weight
by one and preserve the label X on any marked component. -/
theorem saddle_degree_and_mark (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) {input output : Vertex → Bool}
    (hin : Coloring (graph rows) input)
    (hout : Coloring (graph (rows.set r (i,!p))) output)
    (allowed : SaddleAllowed (graph rows) (source r i.val) (source r (i.val + 1)) input output) :
    circleWeight (rows.set r (i,!p)) output + 1 = circleWeight rows input ∧
      ∀ mark, input mark = true → output mark = true := by
  classical
  let b := switchBridge rows spec
  let changed := rows.set r (i,!p)
  change SaddleAllowed (graph rows) b.a b.b input output at allowed
  have oldValid : ∀ e ∈ graph rows, e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices := by
    intro e he
    change e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length
    simpa only [List.length_map] using closedEdges_endpoints he
  have newValid : ∀ e ∈ graph changed, e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices := by
    intro e he
    change e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length
    simpa only [List.length_map, changed, List.length_set] using closedEdges_endpoints he
  have countOld {edges : List Edge} (valid : ∀ e ∈ edges, e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices)
      (rel : ∀ x y, Connected (graph rows) x y ↔ Connected edges x y) :
      circleWeight rows input = totalWeight (componentsOf b.vertices edges) input :=
    (circleWeight_eq rows b.vertices rfl input).trans
      (totalWeight_congr b.vertices b.nodup oldValid valid rel hin)
  have countNew {edges : List Edge} (valid : ∀ e ∈ edges, e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices)
      (rel : ∀ x y, Connected (graph changed) x y ↔ Connected edges x y) :
      circleWeight changed output = totalWeight (componentsOf b.vertices edges) output :=
    (circleWeight_eq changed b.vertices (by simp [changed, b, switchBridge]) output).trans
      (totalWeight_congr b.vertices b.nodup newValid valid rel hout)
  rcases switch_connectivity rows spec with ⟨old,new⟩ | ⟨old,new⟩
  · have splitFalse : ¬ Connected (graph rows) b.a b.b := fun h =>
      b.separate ((old b.a b.b).mp h)
    have rule : saddleRule false (input b.a) (input b.b) (output b.a) (output b.b) = true := by
      simpa [saddleCoefficient, splitFalse] using allowed.2
    have same (x : Vertex) (hx : ¬b.Affected x) : input x = output x := allowed.1 x
      ⟨fun h => hx (.inl ((old b.a x).mp h)),fun h => hx (.inr ((old b.b x).mp h))⟩
    have degree := b.totalWeight_join (fine := input) (coarse := output) (fun {x y} h => hin ((old x y).mpr h))
      (fun {x y} h => hout ((new x y).mpr h)) same
    constructor
    · rw [countOld b.valid old, countNew (fun _ => b.joined_valid) new]
      have h := merge_weight rule
      rw [Int.add_assoc, ← h, Int.add_comm (labelWeight (output b.a)) 1, ← Int.add_assoc] at degree
      exact (Int.add_left_inj _).mp degree.symm
    · intro mark marked
      by_cases h : b.Affected mark
      · have atSource : input b.a = true ∨ input b.b = true := h.elim
          (fun path => .inl ((hin ((old b.a mark).mpr path)).trans marked))
          (fun path => .inr ((hin ((old b.b mark).mpr path)).trans marked))
        exact (hout ((new b.a mark).mpr (joined_from_a b h))).symm.trans (merge_mark rule atSource)
      · exact (same mark h).symm.trans marked
  · have splitTrue : Connected (graph rows) b.a b.b := (old b.a b.b).mpr b.connected_join
    have rule : saddleRule true (input b.a) (input b.b) (output b.a) (output b.b) = true := by
      simpa [saddleCoefficient, splitTrue] using allowed.2
    have same (x : Vertex) (hx : ¬b.Affected x) : input x = output x := by
      have ha : b.Affected b.a := .inl (.refl _)
      have hb : b.Affected b.b := .inr (.refl _)
      exact allowed.1 x
        ⟨fun h => hx ((b.affected_join ((old b.a x).mp h)).mp ha),
          fun h => hx ((b.affected_join ((old b.b x).mp h)).mp hb)⟩
    have degree := b.totalWeight_join (fine := output) (coarse := input) (fun {x y} h => hout ((new x y).mpr h))
      (fun {x y} h => hin ((old x y).mpr h)) (fun x hx => (same x hx).symm)
    constructor
    · rw [countOld (fun _ => b.joined_valid) old, countNew b.valid new]
      have h := split_weight rule
      have degree' : totalWeight (componentsOf b.vertices b.edges) output + labelWeight (input b.a) =
          totalWeight (componentsOf b.vertices b.joined) input +
            (labelWeight (output b.a) + labelWeight (output b.b)) := by
        simpa only [Int.add_assoc] using degree
      have moveOne (w weights : Int) : w + (weights + 1) = (w + 1) + weights := by omega
      rw [← h, moveOne] at degree'
      exact (Int.add_left_inj _).mp degree'
    · intro mark marked
      by_cases h : b.Affected mark
      · have atSource := (hin ((old b.a mark).mpr (joined_from_a b h))).trans marked
        obtain ⟨hx,hy⟩ := split_mark rule atSource
        exact h.elim (fun path => (hout ((new b.a mark).mpr path)).symm.trans hx)
          (fun path => (hout ((new b.b mark).mpr path)).symm.trans hy)
      · exact (same mark h).symm.trans marked

end Jones.Khovanov.BraidSaddleConnectivity
