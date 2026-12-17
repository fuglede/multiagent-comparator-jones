import ArborescentTopology.SolidTransport

/-!
# A vertical filling is simply connected when its meridian normally generates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos
open Direct (verticalChart vertical_chart verticalMark)

variable {X G : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Group G]
    {A : Set Ball} {C : TangleCover X A} {B : Cap ⟨0,1⟩}
    {c : Cochain (filled C B).Space G}

omit [CompactSpace X] [T2Space X] in
theorem vertical_agreement (e : B.cover.port = wall ∘ (rechart verticalMark (by decide)).symm)
    (z : Torus) :
    (filled C B).left (C.port z) = (filled C B).right (wall (verticalChart z)) := by
  refine ((filled C B).seam z).trans (congrArg (filled C B).right ?_)
  change B.cover.port (seam z) = _
  rw [e]
  rfl

omit [CompactSpace X] [T2Space X] in
theorem meridian_zero (e : B.cover.port = wall ∘ (rechart verticalMark (by decide)).symm)
    (h : Flat c) (i : Bool) :
    along (h.pullback (filled C B).left_continuous) (around C i).toPath = 1 := by
  let P := filled C B
  let t := SumBall.position i (2*(0:I).val-1)
  let d : C(Diamond,P.Space) := ⟨fun x => P.right (x,phase (t-1)),
    P.right_continuous.comp (continuous_id.prodMk continuous_const)⟩
  let a : C(Tube,Diamond) := ⟨fun y => rim y.2,rim_continuous.comp continuous_snd⟩
  let f := (leftSide P).comp ((boundaryMap C).comp (side i))
  have s (v : I) : f (spin v) = d (a (spin v)) := by
    refine (vertical_agreement (C := C) e (belt i (spin v))).trans ?_
    change P.right (wall (verticalChart (phase t,(spin v).2))) = _
    rw [vertical_chart]
    rfl
  obtain ⟨_,u⟩ := disk_zero (h.pullback d.continuous)
  let w := parallel h
  have v := w.same (spin.map f.continuous) (spin.map (d.comp a).continuous) s
  exact (along_map h (leftSide P) (around C i).toPath).trans
    (v.trans ((along_map h d ((mk spin).map a)).symm.trans (u.vanish _ _)))

theorem from_left (e : B.cover.port = wall ∘ (rechart verticalMark (by decide)).symm)
    (h : Flat c) {f} (a : Primitive (pull c (filled C B).left) f) :
    ∃ g, Primitive c g := by
  let P := filled C B
  let j := C.port ∘ verticalChart.symm
  have t := a.pullback (C.embedding.continuous.comp verticalChart.symm.continuous)
  have l : pull (pull c P.left) j = pull (pull c P.right) wall := by
    funext x y
    simp only [pull,j,P,Function.comp_apply,vertical_agreement (C := C) e,
      Homeomorph.apply_symm_apply]
  change Primitive (pull (pull c P.left) j) _ at t
  rw [l] at t
  obtain ⟨_,v⟩ := solid_zero (h.pullback P.right_continuous) t
  exact primitive_union P a v

theorem simple_of_generated (s : LocalExtension X)
    (e : B.cover.port = wall ∘ (rechart verticalMark (by decide)).symm)
    {i : Bool} (k : Generated C i) : SimplyConnectedSpace (filled C B).Space := by
  let P := filled C B
  have := C.connected
  have := s.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  have := filling_connected C B.cover
  have d := cover_extension (filling_match C B.cover) s solid_extension torus_extension
  have := d.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.Space)
  apply simply_connected d
  intro H _ c h
  let w := parallel (h.pullback P.left_continuous)
  have t := k (w.loops _) (meridian_zero e h i)
  obtain ⟨_,p⟩ := flat_zero (h.pullback P.left_continuous)
    (x := C.port (side i start)) (fun q => t (.of q))
  exact from_left e h p

end Jones.Arborescent.Pillow.Geometry.Holonomy
