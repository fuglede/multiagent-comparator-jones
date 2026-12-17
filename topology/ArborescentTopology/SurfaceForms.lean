import ArborescentTopology.FaceRelation

/-!
# Vanishing periods force a spherical base in the one-polygon presentations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

/-- A bouquet of circles with the common origin identified. -/
abbrev Bouquet (n : ℕ) :=
  {z : Fin n → Angle // ∃ i, ∀ j, j ≠ i → z j = 0}

variable {n : ℕ}

def edge (i : Fin n) (x : Angle) : Bouquet n :=
  ⟨fun j => if j = i then x else 0,i,fun _ e => ite_eq_right e⟩

theorem edge_continuous (i : Fin n) : Continuous (edge i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp [h];exact continuous_id
  simp [h];exact continuous_const

def readEdges (i j : Fin n) (z : Bouquet n) := (z.val i,z.val j)

def twoEdges {i j : Fin n} (e : i ≠ j) : TwoLoops (Bouquet n) where
  read := readEdges i j
  x := edge i
  y := edge j
  continuous := ((continuous_apply _).comp continuous_subtype_val).prodMk
    ((continuous_apply _).comp continuous_subtype_val)
  left := edge_continuous i
  right := edge_continuous j
  first t := by simp [readEdges,edge,e.symm]
  second t := by simp [readEdges,edge,e]

theorem polygon_nonzero {n : ℕ} (a : 2 ≤ n) {f : Angle → Bouquet n} (h : Continuous f) :
    ¬Vanishing (OneFace f) :=
  face_nonzero (twoEdges (i:=⟨0,by omega⟩) (j:=⟨1,by omega⟩)
    (fun p => Nat.zero_ne_one (congrArg Fin.val p))) h

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

theorem Vanishing.homeo (a : Vanishing B) (e : B ≃ₜ X) : Vanishing X := by
  intro G _ c h
  have t := (a (h.pullback e.continuous)).pullback e.symm.continuous
  change Exact (pull c (e ∘ e.symm)) at t
  rw [show e ∘ e.symm = id from funext e.apply_symm_apply] at t
  exact t

/-- Input is a surface in polygonal normal form. No orientation or
choice of attaching word is required in the many-edge case. -/
inductive Polygonal (B : Type) [TopologicalSpace B] : Prop
  | sphere (e : B ≃ₜ Round)
  | crosscap (e : B ≃ₜ Projective.Surface)
  | polygon {n : ℕ} (a : 2 ≤ n) {f : Angle → Bouquet n} (c : Continuous f)
      (e : B ≃ₜ OneFace f)

theorem Polygonal.spherical (p : Polygonal B) (a : Vanishing B) : Nonempty (B ≃ₜ Round) := by
  cases p with
  | sphere e => exact ⟨e⟩
  | crosscap e => exact (Projective.nonzero (a.homeo e)).elim
  | polygon h t e => exact (polygon_nonzero h t (a.homeo e)).elim

theorem closed_base [CompactSpace X] [T2Space B] {q : X → B}
    (p : Projection q) (b : Polygonal B) (m : ClosedThree X) (x : X)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup X x))) : Nonempty (B ≃ₜ Round) :=
  b.spherical (p.vanishing (vanishing m x u))

theorem capped_base [CompactSpace X] [T2Space B] {q : X → B}
    (p : Projection q) (b : Polygonal B) {i : Torus → X} {y : B}
    (e : ∀ t, q (i t) = y) (d : Detects i) : Nonempty (B ≃ₜ Round) :=
  b.spherical (p.capped e d)

end Jones.Arborescent.Pillow.Geometry.Graph
