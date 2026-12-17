import ArborescentTopology.RationalGenerator

/-!
# Reading the group of an annular sum and the group of a filling
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

def LoopsIn (w : System X G) (H : Subgroup G) (x : X) :=
  ∀ p : Route x x, w.val p ∈ H

def GeneratorAt (C : TangleCover X A) (i : Bool) (n : ℤ) :=
  (∀ p : AtPort C i, ∃ k : ℤ, p = across C i ^ k) ∧ around C i = across C i ^ n

theorem GeneratorAt.powers {i : Bool} {n : ℤ} (h : GeneratorAt C i n)
    (w : System X G) (H : Subgroup G) (j : w.val (across C i).toPath ∈ H) :
    LoopsIn w H (C.port (side i start)) := by
  intro p
  obtain ⟨k,e⟩ := h.1 (FundamentalGroup.fromPath p)
  change w.loops _ (FundamentalGroup.fromPath p) ∈ H
  rw [e,map_zpow]
  exact H.zpow_mem j _

theorem GeneratorAt.angular {i : Bool} {n : ℤ} (h : GeneratorAt C i n)
    (w : System X G) : w.val (around C i).toPath = (w.val (across C i).toPath)^n :=
  (congrArg (w.loops _) h.2).trans (map_zpow (w.loops _) _ _)

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem annular_generators {m n : ℤ} (s : LocalExtension X) (t : LocalExtension Y)
    (a : GeneratorAt C true m) (b : GeneratorAt D false n)
    (w : System (attachments C D).Space G) :
    ∃ x y : G, x^m = y^n ∧
      w.val (across (horizontal_sum C D) false).toPath = y*x ∧
      w.val (around (horizontal_sum C D) false).toPath = x^m ∧
      ∀ H : Subgroup G, x ∈ H → y ∈ H →
        LoopsIn w H ((horizontal_sum C D).port (side false start)) := by
  let P := attachments C D
  let L := w.pullback (leftSide P)
  let R := w.pullback (rightSide P)
  let f := (leftSide P).comp (boundaryMap C)
  let g := (rightSide P).comp (boundaryMap D)
  let h := boundaryMap (horizontal_sum C D)
  have e : L.val (around C true).toPath = R.val (around D false).toPath :=
    w.same (((spin.map (side true).continuous).map C.embedding.continuous).map P.left_continuous)
      (((spin.map (side false).continuous).map D.embedding.continuous).map P.right_continuous)
      (fun z => P.seam (spin z))
  refine ⟨L.val (across C true).toPath,R.val (across D false).toPath,
    (a.angular L).symm.trans (e.trans (b.angular R)),?_,?_,?_⟩
  · have j := w.product f g h (outer_left C D) (outer_right C D) P.seam
    unfold System.pullback at j
    simp only [f,g,map_comp] at j
    exact j
  · have j := w.longitudinal f h (outer_left C D)
    unfold System.pullback at j
    simp only [f,map_comp] at j
    exact j.trans (a.angular L)
  intro H l r
  have q : (horizontal_sum C D).port (side false start) = P.left (P.l start) :=
    (outer_left C D start).trans (congrArg (P.left ∘ C.port) (start_same false true))
  rw [q]
  have u := cover_extension (attach_match C D) s t tube_extension
  have := tube_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Tube)
  exact seam_generates P s t u start w H (a.powers L H l) (b.powers R H r)

omit [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] in
theorem port_relations (C : TangleCover X A) (D : TangleCover Y B)
    (w : System (filling C D).Space G) :
    let l := w.pullback (leftSide (filling C D))
    let r := w.pullback (rightSide (filling C D))
    l.val (across C false).toPath = (r.val (across D true).toPath)⁻¹ ∧
    l.val (around C false).toPath = r.val (around D true).toPath := by
  let P := filling C D
  let R := w.pullback (rightSide P)
  obtain ⟨u,v⟩ := reflected R D (outlet P)
    (fun z => congrArg D.port (Direct.seam_belt false z))
    (fun z => congrArg D.port (Direct.seam_belt true z))
  have eq (p : Route (side false start) (side false start)) :
      w.val ((p.map (inlet P)).map (leftSide P)) =
        w.val ((p.map (outlet P)).map (rightSide P)) := by
    induction p using _root_.Path.Homotopic.Quotient.ind with
    | mk p =>
      exact w.same ((p.map P.a.continuous).map P.left_continuous)
        ((p.map P.b.continuous).map P.right_continuous) (fun z => P.seam (p z))
  exact ⟨(eq _).trans u,(eq _).trans v⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
