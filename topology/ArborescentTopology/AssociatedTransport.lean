import ArborescentTopology.AssociatedCover

/-!
# Computing labels of lifted paths in an associated covering
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open _root_.Path.Homotopic.Quotient

variable {X Y G S : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G S] (w : System X G) (s : Periods.Small X) [LocallyPathConnectedSpace X]
    {x y : X}

namespace Associated

theorem transport (p : _root_.Path x y)
    {f : I → Associated S (w.increment s)} (a : Continuous f) (b : ∀ t, (f t).base = p t) :
    w.val (.mk p) • (f 0).label = (f 1).label := by
  let v (t) := w.val (.mk (p.subpath 0 t))
  have u : Primitive (pull (w.increment s) p) v :=
    w.accumulated s (c := w.increment s) (ContinuousMap.id _) (fun _ => Eventually.of_forall fun _ => rfl) p
  let g (t : I) : Associated S (w.increment s) := ⟨p t,v t • (f 0).label⟩
  have t : Continuous g := by
    refine Associated.continuous p.continuous ?_
    intro z
    filter_upwards [u z] with l m
    change w.increment s (p z) (p l) * v z = v l at m
    change w.increment s (p z) (p l) • v z • (f 0).label = v l • (f 0).label
    rw [← mul_smul,m]
  have z : v 0 = 1 := by
    unfold v
    rw [_root_.Path.subpath_self,mk_refl,w.refl]
  have j : g 0 = f 0 := by
    unfold g
    rw [z,one_smul,← b]
  have e : f = g := (cover S (w.flat s)).eq_of_comp_eq a t (funext b) 0 j.symm
  have l : v 1 = w.val (.mk p) := by
    unfold v
    rw [_root_.Path.subpath_zero_one,w.cast]
  exact (congrArg (fun t => t • (f 0).label) l.symm).trans
    (congrArg label (congrFun e.symm 1))

theorem global {g : X → Associated S (w.increment s)} (a : Continuous g) (e : ∀ x, (g x).base = x)
    (p : Route x y) : w.val p • (g x).label = (g y).label := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    have j := transport w s p (a.comp p.continuous) (fun t => e _)
    simpa only [Function.comp_apply,p.source,p.target] using j

theorem coset (H : Subgroup G) (g h : G) :
    g • (QuotientGroup.mk 1 : G ⧸ H) = h • (QuotientGroup.mk 1 : G ⧸ H) ↔ h⁻¹ * g ∈ H := by
  rw [eq_comm]
  change (QuotientGroup.mk (h * 1) : G ⧸ H) = QuotientGroup.mk (g * 1) ↔ _
  rw [mul_one,mul_one,QuotientGroup.eq]

end Associated

end Jones.Arborescent.Pillow.Geometry.Holonomy
