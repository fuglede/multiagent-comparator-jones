import ArborescentTopology.StaticSum
import ArborescentTopology.DimensionImports

/-!
# Finite-dimensionality of rational cyclic cohomology under assembly
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

attribute [local instance] Branched.two_pos

variable {X Y Z T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T]

theorem Indexing.finite {c : Cochain X ℤ} {n : ℤ} (a : Indexing c n) (t : n ≠ 0) :
    Module.Finite ℚ (H0 (Sheet c)) := by
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr t⟩
  exact Module.Finite.equiv a.equivalence

theorem Indexing.dimension {c : Cochain X ℤ} {n : ℤ} (a : Indexing c n) (t : n ≠ 0) :
    Module.finrank ℚ (H0 (Sheet c)) = n.natAbs := by
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr t⟩
  exact a.equivalence.finrank_eq.symm.trans ((Module.finrank_pi ℚ).trans (ZMod.card _))

theorem UnionSquare.surjective (Q : UnionSquare Z X Y T) (k : Subsingleton (H1 Z)) :
    Function.Surjective Q.restrictOne := by
  intro u
  apply LinearMap.mem_range.mp
  rw [Q.at_pieces_one]
  exact LinearMap.mem_ker.mpr (k.elim _ _)

theorem UnionSquare.finite (Q : UnionSquare Z X Y T) (k : Subsingleton (H1 Z))
    (p : Module.Finite ℚ (H0 Z)) (a : Module.Finite ℚ (H1 X)) (b : Module.Finite ℚ (H1 Y)) :
    Module.Finite ℚ (H1 T) :=
  Module.Finite.of_exact (LinearMap.exact_iff.mpr Q.at_total.symm) (Q.surjective k)

variable {A B : Set Ball} {U : Piece A} {W : Piece B} {x y : V}

def FinitePiece (U : Piece A) (v : V) :=
  ∀ n : ℤ, n ≠ 0 → ∀ c : Cochain U.X ℤ, Closed c → Traces U.cover.port v c (-n) →
    Module.Finite ℚ (H1 (Sheet c))

theorem horizontal_finite : FinitePiece Piece.horizontal ⟨1,0⟩ := by
  intro n t c h u
  have : Subsingleton (H1 (Sheet c)) := one_trivial fun _ =>
    solid_leaf Piece.horizontal.cover.embedding.continuous horizontal_profile.primitive
      u (neg_ne_zero.mpr t) h
  infer_instance

theorem undo_mark (p : Profile U.cover.port x) (g : M) (l : V) (w : g.det = 1)
    {c : Cochain U.X ℤ} (h : Closed c) {n : ℤ}
    (j : Traces (U.mark g l w).cover.port (g.act x) c n) :
    Traces U.cover.port x c n := by
  obtain ⟨a,t,_⟩ := p.restrict h
  have u : Traces (U.mark g l w).cover.port (g.act x) c a := t.mark ⟨g,l⟩
  rw [← u.unique j (p.marked g l w).primitive]
  exact t

theorem FinitePiece.marked (s : FinitePiece U x) (p : Profile U.cover.port x)
    (g : M) (l : V) (w : g.det = 1) : FinitePiece (U.mark g l w) (g.act x) :=
  fun n t c h j => s n t c h (undo_mark p g l w h j)

theorem FinitePiece.sum (s : FinitePiece U x) (t : FinitePiece W y) (p : Profile U.cover.port x)
    (q : Profile W.cover.port y) (l : LocalExtension U.X) (r : LocalExtension W.X)
    (a : Primitive (x.sum y)) : FinitePiece (U.sum W) (x.sum y) := by
  let P := attachments U.cover W.cover
  change ∀ n : ℤ, n ≠ 0 → ∀ c : Cochain P.Space ℤ, Closed c → Traces (outer U.cover W.cover) (x.sum y) c (-n) → Module.Finite ℚ (H1 (Sheet c))
  intro n k c h u
  let Q := lifted P c
  obtain ⟨b,d,_⟩ := weights p q a h u
  have L (e : y.q ≠ 0) := s _ (mul_ne_zero k e) _ (h.pullback P.left_continuous) b
  have R (e : x.q ≠ 0) := t _ (mul_ne_zero k e) _ (h.pullback P.right_continuous) d
  by_cases i : x.q = 0
  · have j := L (by rcases right_unit a i with j|j <;> omega)
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ (left_zero p q a h u i)).symm
  by_cases j : y.q = 0
  · have z := R i
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ (right_zero p q a h u j)).symm
  have f := mul_ne_zero (mul_ne_zero k i) j
  obtain ⟨_,_,_,⟨g⟩⟩ := sum_indices p q l r a h u
  exact Q.finite (one_trivial fun _ => sum_seam p q a h u f) (g.finite (neg_ne_zero.mpr f)) (L j) (R i)

theorem diagram_finite (d : Diagram) (a : Primitive d.raw.vec) :
    FinitePiece (Piece.diagram d) d.raw.vec := by
  induction d with
  | horizontal => exact horizontal_finite
  | vertical =>
    exact horizontal_finite.marked horizontal_profile M.turn ⟨0,0⟩ (by decide)
  | tile b =>
    have t := horizontal_finite.marked horizontal_profile _ ⟨0,0⟩
      (Redraw.twist_det (SumBall.exponent b))
    cases b <;> exact t
  | turn d ih =>
    have p := Primitive.of_mark (m := M.turn) a
    exact (ih p).marked (diagram_profile d p) M.turn ⟨0,1⟩ (by decide)
  | translate k d ih =>
    have t := (ih a).marked (diagram_profile d a) M.one k (by decide)
    rw [action_one] at t
    exact t
  | sum d e ih jh =>
    have k : Primitive (d.raw.vec.sum e.raw.vec) := a
    obtain ⟨p,q,_⟩ := k.parts
    exact (ih p).sum (jh q) (diagram_profile d p) (diagram_profile e q)
      (diagram_extension d) (diagram_extension e) k

theorem finite_dual (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) :
    let U := Piece.diagram d
    Module.Finite ℚ (IntegralModule U.X (U.cover.port (wrap z)) →+ ℚ) := by
  obtain ⟨c,h,_,t,_,_,F,_⟩ := diagram d a z
  have := diagram_finite d a 1 one_ne_zero c h t
  exact Module.Finite.equiv F

end Jones.Arborescent.Pillow.Geometry.Alexander
