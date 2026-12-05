import Proofs.BarNatanDifferential
import Proofs.BarNatanLocalAlgebra

/-!
# Geometric Bar–Natan saddles

The two smoothings of a crossing are the cut and joined graphs. The
diagonal local rule propagates a common color over the cut and leaves
every unaffected component fixed.
-/

namespace Jones.Khovanov.BarNatanGeometricSaddles

open SmoothingOrientation ResolutionComponents ComponentGraph CutPermutation
open ResolutionLabelDegree BraidFaceQuotient BraidSaddleConnectivity

variable {n : Nat}

theorem connected_sources_after_switch (old : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : old[r]? = some (i,p)) :
    let b := switchBridge old spec
    Connected (graph (old.set r (i,!p))) b.a b.b ↔ ¬Connected (graph old) b.a b.b := by
  let b := switchBridge old spec
  rcases switch_connectivity old spec with ⟨cut, joined⟩ | ⟨joined, cut⟩
  · exact ⟨fun _ h => b.separate ((cut _ _).mp h), fun _ => (joined _ _).mpr b.connected_join⟩
  · exact ⟨fun h => (b.separate ((cut _ _).mp h)).elim,
      fun h => (h ((joined _ _).mpr b.connected_join)).elim⟩

private theorem outside_cut_iff (b : Bridge) {edges : List Edge}
    (rel : (∀ x y, Connected edges x y ↔ Connected b.edges x y) ∨
      (∀ x y, Connected edges x y ↔ Connected b.joined x y)) (x : Vertex) :
    outsideSaddle edges b.a b.b x ↔ ¬b.Affected x := by
  rcases rel with cut | joined
  · simp [outsideSaddle, Bridge.Affected, cut, not_or]
  · constructor
    · rintro ⟨ha, hb⟩ (hx | hx)
      · exact ha ((joined _ _).mpr (b.lift hx))
      · exact hb ((joined _ _).mpr (b.lift hx))
    · intro hx
      exact ⟨fun h => hx ((b.affected_join ((joined _ _).mp h)).mp (.inl (.refl _))),
        fun h => hx ((b.affected_join ((joined _ _).mp h)).mp (.inr (.refl _)))⟩

/-- Agreement on unaffected circles and one color at all four saddle
ends is equivalent to equality of the two padded vertex colorings. -/
theorem diagonal_iff (old : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : old[r]? = some (i,p)) {input output : Vertex → Bool}
    (hin : Coloring (graph old) input)
    (hout : Coloring (graph (old.set r (i,!p))) output) :
    let b := switchBridge old spec
    ((∀ x, outsideSaddle (graph old) b.a b.b x → input x = output x) ∧
      input b.a = input b.b ∧ input b.a = output b.a ∧ input b.a = output b.b) ↔
        input = output := by
  let b := switchBridge old spec
  let next := old.set r (i,!p)
  change ((∀ x, outsideSaddle (graph old) b.a b.b x → input x = output x) ∧
    input b.a = input b.b ∧ input b.a = output b.a ∧ input b.a = output b.b) ↔ input = output
  have conn := switch_connectivity old spec
  dsimp only at conn
  have keep (edges : List Edge)
      (rel : (∀ x y, Connected edges x y ↔ Connected b.edges x y) ∨
        (∀ x y, Connected edges x y ↔ Connected b.joined x y))
      {x y : Vertex} (h : Connected b.edges x y) : Connected edges x y := by
    rcases rel with cut | joined
    · exact (cut _ _).mpr h
    · exact (joined _ _).mpr (b.lift h)
  have oldPart : (∀ x y, Connected (graph old) x y ↔ Connected b.edges x y) ∨
      (∀ x y, Connected (graph old) x y ↔ Connected b.joined x y) :=
    conn.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have nextPart : (∀ x y, Connected (graph next) x y ↔ Connected b.edges x y) ∨
      (∀ x y, Connected (graph next) x y ↔ Connected b.joined x y) :=
    conn.elim (fun h => .inr h.2) (fun h => .inl h.2)
  constructor
  · rintro ⟨outside, ha, haa, hab⟩
    funext x
    by_cases hx : b.Affected x
    · rcases hx with hx | hx
      · exact (hin (keep _ oldPart hx)).symm.trans
          (haa.trans (hout (keep _ nextPart hx)))
      · exact (hin (keep _ oldPart hx)).symm.trans
          (ha.symm.trans (hab.trans (hout (keep _ nextPart hx))))
    · exact outside x ((outside_cut_iff b oldPart x).mpr hx)
  · intro eq
    have same : input b.a = input b.b := by
      rcases conn with ⟨_, joined⟩ | ⟨joined, _⟩
      · rw [eq]
        exact hout ((joined _ _).mpr b.connected_join)
      · exact hin ((joined _ _).mpr b.connected_join)
    exact ⟨fun x _ => congrFun eq x, same, congrFun eq b.a, same.trans (congrFun eq b.b)⟩

/-- A saddle with a common color on its incident circles gains one
copy of that label weight on a split and loses one on a merge. -/
theorem sameColor_weight (old : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : old[r]? = some (i,p)) {color : Vertex → Bool}
    (hin : Coloring (graph old) color)
    (hout : Coloring (graph (old.set r (i,!p))) color) :
    let b := switchBridge old spec
    (Connected (graph old) b.a b.b →
      circleWeight (old.set r (i,!p)) color = circleWeight old color + labelWeight (color b.a)) ∧
    (¬Connected (graph old) b.a b.b →
      circleWeight (old.set r (i,!p)) color = circleWeight old color - labelWeight (color b.a)) := by
  classical
  let b := switchBridge old spec
  let next := old.set r (i,!p)
  have hVertices : b.vertices = closedVertices n next.length := by
    simp [b, next, switchBridge]
  have weight (rs : List (SmoothRow n)) (vs : b.vertices = closedVertices n rs.length)
      (hColor : Coloring (graph rs) color) {edges : List Edge}
      (valid : ∀ e ∈ edges, e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices)
      (rel : ∀ x y, Connected (graph rs) x y ↔ Connected edges x y) :
      circleWeight rs color = totalWeight (componentsOf b.vertices edges) color := by
    have hvalid : ∀ e ∈ graph rs, e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices := by
      intro e he
      simpa only [vs, List.length_map] using closedEdges_endpoints he
    have h : circleWeight rs color = totalWeight (componentsOf b.vertices (graph rs)) color := by
      rw [vs]
      simp only [circleWeight, closedComponents, componentsOf, graph, List.length_map]
    exact h.trans (totalWeight_congr b.vertices b.nodup hvalid valid rel hColor)
  rcases switch_connectivity old spec with ⟨cut, joined⟩ | ⟨joined, cut⟩
  · have no : ¬Connected (graph old) b.a b.b := fun h => b.separate ((cut _ _).mp h)
    refine ⟨fun h => (no h).elim, fun _ => ?_⟩
    change circleWeight next color = circleWeight old color - labelWeight (color b.a)
    have degree := b.totalWeight_join (fine := color) (coarse := color)
      (fun {x y} h => hin ((cut x y).mpr h)) (fun {x y} h => hout ((joined x y).mpr h))
      (fun _ _ => rfl)
    have same := hout ((joined _ _).mpr b.connected_join)
    rw [weight old rfl hin b.valid cut,
      weight next hVertices hout (fun _ => b.joined_valid) joined]
    rw [← same] at degree
    omega
  · have yes : Connected (graph old) b.a b.b := (joined _ _).mpr b.connected_join
    refine ⟨fun _ => ?_, fun h => (h yes).elim⟩
    change circleWeight next color = circleWeight old color + labelWeight (color b.a)
    have degree := b.totalWeight_join (fine := color) (coarse := color)
      (fun {x y} h => hout ((cut x y).mpr h)) (fun {x y} h => hin ((joined x y).mpr h))
      (fun _ _ => rfl)
    have same := hin yes
    rw [weight old rfl hin (fun _ => b.joined_valid) joined,
      weight next hVertices hout b.valid cut]
    rw [← same] at degree
    omega

end Jones.Khovanov.BarNatanGeometricSaddles
