import ArborescentTopology.LiftedSeam

/-!
# Winding indices on the lifted gluing and exactness of cylinder pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Patch

attribute [local instance] Branched.two_pos

variable {G : Type} [AddCommGroup G]
variable {A B : Set Ball} {U : Piece A} {W : Piece B} {x y : V}
variable {n : ℤ}

theorem nonzero_trace {X : Type} [TopologicalSpace X] {i : Torus → X} {v : V}
    {c : Cochain X ℤ} (k : Continuous i) (a : Primitive v) (t : Traces i v c n)
    (h : n ≠ 0) : ¬ Exact c := by
  intro u
  have b : Traces i v c 0 := by
    simpa [Traces] using Row.of_exact (u.pullback k)
  exact h (t.unique b a)

theorem solid_leaf {i : Torus → Solid} {c : Cochain Solid ℤ}
    (k : Continuous i) (a : Primitive x) (t : Traces i x c n) (h : n ≠ 0)
    (l : Closed c) {b : Cochain (Sheet c) G} (p : Closed b) : Exact b := by
  obtain ⟨m,e⟩ := l.solid
  have j : m ≠ 0 := by
    rintro rfl
    exact nonzero_trace k a t h e.zero
  exact solid_exact e j p

theorem piece_index (p : Profile U.cover.port x) (e : LocalExtension U.X)
    {c : Cochain U.X ℤ} (h : Closed c) (u : Traces U.cover.port x c (-n)) :
    Nonempty (Indexing c n) := by
  have := U.cover.connected
  exact trace_index p U.cover.embedding.continuous e h u

theorem sum_indices (p : Profile U.cover.port x) (q : Profile W.cover.port y)
    (l : LocalExtension U.X) (r : LocalExtension W.X) (a : Primitive (x.sum y))
    {c : Cochain (U.sum W).X ℤ} (h : Closed c)
    (u : Traces (U.sum W).cover.port (x.sum y) c (-n)) :
    let P := attachments U.cover W.cover
    Nonempty (Indexing c n) ∧
    Nonempty (Indexing (pull c P.left) (n*y.q)) ∧
    Nonempty (Indexing (pull c P.right) (n*x.q)) ∧
    Nonempty (Indexing (pull (pull c P.left) P.l) (-(n*x.q*y.q))) := by
  obtain ⟨j,k,b⟩ := weights p q a h u
  obtain ⟨w⟩ := winding b
  have := interval_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := I)
  refine ⟨piece_index (U := U.sum W) (p.sum q a) ?_ h u,
    piece_index p l (h.pullback (attachments _ _).left_continuous) j,
    piece_index q r (h.pullback (attachments _ _).right_continuous) k,⟨w.indexing⟩⟩
  exact extend_sum l r

theorem sum_seam (p : Profile U.cover.port x) (q : Profile W.cover.port y)
    (a : Primitive (x.sum y))
    {c : Cochain (U.sum W).X ℤ} (h : Closed c)
    (u : Traces (U.sum W).cover.port (x.sum y) c (-n)) (s : n*x.q*y.q ≠ 0)
    {b : Cochain (Sheet (pull (pull c (attachments U.cover W.cover).left)
      (attachments U.cover W.cover).l)) G} (t : Closed b) : Exact b :=
  tube_exact (weights p q a h u).2.2 (neg_ne_zero.mpr s) t

end Jones.Arborescent.Pillow.Geometry.Alexander
