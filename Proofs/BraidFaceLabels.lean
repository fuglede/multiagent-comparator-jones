import Proofs.BraidFaceQuotient
import Proofs.CutLabels

namespace Jones.BraidFaceQuotient

open SmoothingOrientation ResolutionComponents ComponentGraph
open CutPermutation Khovanov.FourTailFaces

/-- The nonzero coefficient test on actual named circles. Each labeling
is assumed to be constant along the corresponding resolution graph.
This rule takes only the initial graph and the two saddle sources. -/
noncomputable def saddleCoefficient (edges : List Edge) (u v : Vertex)
    (input output : Vertex → Bool) : Bool := by
  classical
  exact saddleRule (decide (Connected edges u v)) (input u) (input v) (output u) (output v)

def outsideSaddle (edges : List Edge) (u v x : Vertex) : Prop :=
  ¬Connected edges u x ∧ ¬Connected edges v x

def SaddleAllowed (edges : List Edge) (u v : Vertex) (input output : Vertex → Bool) : Prop :=
  (∀ x, outsideSaddle edges u v x → input x = output x) ∧
    saddleCoefficient edges u v input output = true

namespace Face

variable (face : Face n)

def graph (corner : Corner) : List Edge :=
  closedEdges ((face.rowsAt corner).map toRouting)

def labelPorts (l : Vertex → Bool) : Labels :=
  Quad.ofFunction fun a => l (face.tailVertex a)

theorem labelPorts_get (l : Vertex → Bool) (a : Port) :
    (face.labelPorts l).get a = l (face.tailVertex a) :=
  Quad.get_ofFunction _ a

private theorem color_ports {corner : Corner} {l : Vertex → Bool}
    (h : Coloring (face.graph corner) l) :
    constantOnCycles (face.permutationAt corner) (face.labelPorts l) = true := by
  apply (constantOnCycles_iff _ _).mpr
  intro a b hab
  rw [face.labelPorts_get, face.labelPorts_get]
  exact h ((face.connected_corner_iff_sameCycle corner a b).mpr hab)

theorem cut_path_at (corner : Corner) {x y : Vertex} (h : Connected face.cut.edges x y) :
    Connected (face.graph corner) x y :=
  (face.connected_at_iff_completed corner x y).mpr (face.cut.lift_cut_path _ h)

theorem affected_at (corner : Corner) (s : Saddle) (i : Port) :
    unfixed (face.permutationAt corner) s i = true ↔
      Connected (face.graph corner) (face.tailVertex s.left) (face.tailVertex i) ∨
      Connected (face.graph corner) (face.tailVertex s.right) (face.tailVertex i) := by
  simp only [unfixed, Bool.or_eq_true, graph, face.connected_corner_iff_sameCycle]

private theorem outsideCut_outsideSaddle (corner : Corner) (s : Saddle) {x : Vertex}
    (hx : ¬face.cut.Affected x) :
    outsideSaddle (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right) x := by
  have aux (i : Port) : ¬ Connected (face.graph corner) (face.tailVertex i) x := by
    intro he
    have hc := (face.connected_at_iff_completed corner _ _).mp he.symm
    exact hx ⟨face.ofPort i, face.cut.unaffected _ (fun a h => hx ⟨a,h⟩) hc⟩
  exact ⟨aux _, aux _⟩

private theorem keep_unmoved_iff (corner next : Corner) (s : Saddle) {input output : Vertex → Bool}
    (hin : Coloring (face.graph corner) input) (hout : Coloring (face.graph next) output) :
    (∀ x, outsideSaddle (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right) x →
      input x = output x) ↔
    (ports.all fun i => unfixed (face.permutationAt corner) s i ||
      (face.labelPorts input).get i == (face.labelPorts output).get i) = true ∧
      ∀ x, ¬face.cut.Affected x → input x = output x := by
  constructor
  · intro hm
    refine ⟨?_, fun x hx => hm x (face.outsideCut_outsideSaddle corner s hx)⟩
    apply List.all_eq_true.mpr
    intro i _
    by_cases h : unfixed (face.permutationAt corner) s i = true
    · simp [h]
    · have houtside : outsideSaddle (face.graph corner) (face.tailVertex s.left)
          (face.tailVertex s.right) (face.tailVertex i) := by
        exact ⟨fun he => h ((face.affected_at corner s i).2 (.inl he)),
          fun he => h ((face.affected_at corner s i).2 (.inr he))⟩
      simp [labelPorts_get, hm _ houtside]
  · rintro ⟨hm, hOutside⟩ x hFixed
    by_cases hx : face.cut.Affected x
    · obtain ⟨a, ha⟩ := hx
      let i := face.toPort a
      have hPort : face.tailVertex i = a.val := congrArg Subtype.val (face.ofPort_toPort a)
      have hPath : Connected face.cut.edges x (face.tailVertex i) := hPort.symm ▸ ha
      have hFirst := face.cut_path_at corner hPath
      have hSecond := face.cut_path_at next hPath
      have hNot : unfixed (face.permutationAt corner) s i ≠ true := by
        intro he
        rcases (face.affected_at corner s i).mp he with he | he
        · exact hFixed.1 (he.trans hFirst.symm)
        · exact hFixed.2 (he.trans hFirst.symm)
      have he := List.all_eq_true.mp hm i (mem_ports i)
      have hl : input (face.tailVertex i) = output (face.tailVertex i) := by
        simpa [labelPorts_get, hNot] using he
      exact (hin hFirst).trans (hl.trans (hout hSecond).symm)
    · exact hOutside x hx

/-- A face saddle is exactly the finite four-tail saddle on the parts
meeting the cut, with the background labels unchanged. -/
theorem saddleAllowed_iff (corner next : Corner) (s : Saddle)
    (perm : face.permutationAt next = switch (face.permutationAt corner) s)
    {input output : Vertex → Bool}
    (hin : Coloring (face.graph corner) input) (hout : Coloring (face.graph next) output) :
    SaddleAllowed (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right) input output
      ↔ allowed (face.permutationAt corner) s (face.labelPorts input) (face.labelPorts output) = true ∧
        ∀ x, ¬face.cut.Affected x → input x = output x := by
  classical
  have hColorIn := face.color_ports hin
  have hColorOut := face.color_ports hout
  rw [perm] at hColorOut
  have hDecide :
      (decide (Connected (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right))) =
        sameCycle (face.permutationAt corner) s.left s.right := by
    have hEq := face.connected_corner_iff_sameCycle corner s.left s.right
    cases hs : sameCycle (face.permutationAt corner) s.left s.right
    · have hNot : ¬Connected (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right) :=
        fun h => by have h' := hEq.mp h; simp [hs] at h'
      simp [hNot]
    · have hYes : Connected (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right) :=
        hEq.mpr hs
      simp [hYes]
  have hRule :
      saddleCoefficient (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right) input output =
      saddleRule (sameCycle (face.permutationAt corner) s.left s.right)
        (input (face.tailVertex s.left)) (input (face.tailVertex s.right))
        (output (face.tailVertex s.left)) (output (face.tailVertex s.right)) := by
    simp only [saddleCoefficient, hDecide]
  unfold SaddleAllowed
  rw [face.keep_unmoved_iff corner next s hin hout, hRule]
  simp only [allowed, hColorIn, hColorOut, Bool.true_and, Bool.and_eq_true, face.labelPorts_get]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

end Face

end Jones.BraidFaceQuotient
