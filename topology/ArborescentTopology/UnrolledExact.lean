import ArborescentTopology.UnrolledIndex

/-!
# Vanishing on each lifted solid torus or annulus of nonzero winding
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Patch

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]
variable {c : Cochain (X × Angle) ℤ} {n : ℤ}

theorem Winding.exact (w : Winding c n) (h : n ≠ 0) {b : Cochain (Sheet c) G}
    (j : ∀ i : ZMod n.natAbs, Exact (pull b (w.lane (Winding.origin i)))) : Exact b := by
  choose F l using j
  refine ⟨fun p => F (w.number p) (w.position p),fun p => ?_⟩
  let i := w.number p
  let z := w.position p
  have t := (w.open_lane (Winding.origin i)).image_mem_nhds (l i z)
  rw [show w.lane (Winding.origin i) z = p from w.recover p] at t
  filter_upwards [t] with q a
  obtain ⟨u,e,rfl⟩ := a
  change b (w.lane (Winding.origin i) z) (w.lane (Winding.origin i) u) = F i u - F i z at e
  rw [show w.lane (Winding.origin i) z = p from w.recover p] at e
  rw [w.number_lane,Winding.cast_origin,w.position_lane h]
  exact e

def Shrinks (X : Type) [TopologicalSpace X] :=
  ∃ (H : C(I × X,X)) (o : X), (∀ x, H (0,x) = o) ∧ ∀ x, H (1,x) = x

theorem interval_shrinks : Shrinks I := by
  refine ⟨⟨fun z => z.1*z.2,by fun_prop⟩,0,fun x => ?_,fun x => ?_⟩
  · exact zero_mul _
  exact one_mul _

theorem diamond_shrinks : Shrinks Diamond := by
  exact ⟨⟨fun z => contract z.1 z.2,contract_continuous⟩,contract 0 (endpoint false),
    fun _ => Subtype.ext (by simp [contract]),contract_one⟩

theorem copy_exact (a : Shrinks X) {b : Cochain (X × ℝ) G} (t : Closed b) : Exact b := by
  obtain ⟨H,o,u,j⟩ := a
  let f : C(I × (X × ℝ),X × ℝ) := ⟨fun z => (H (z.1,z.2.1),z.1.val*z.2.2),by fun_prop⟩
  have k := t.contract f (o,0) (fun z => by
    change (H (0,z.1),((0:I):ℝ)*z.2) = _
    simp [u])
  have e : (fun y => f (1,y)) = id := by
    funext y
    change (H (1,y.1),((1:I):ℝ)*y.2) = y
    simp [j]
  rw [e] at k
  exact k

theorem cylinder_exact (a : Shrinks X) (p : Circ c n) (h : n ≠ 0)
    {b : Cochain (Sheet c) G} (t : Closed b) : Exact b := by
  obtain ⟨w⟩ := winding p
  exact w.exact h (fun i => copy_exact a (t.pullback (w.continuous_lane _)))

theorem tube_exact {c : Cochain Tube ℤ} (p : Circ c n) (h : n ≠ 0)
    {b : Cochain (Sheet c) G} (t : Closed b) : Exact b :=
  cylinder_exact interval_shrinks p h t

theorem solid_exact {c : Cochain Solid ℤ} (p : Circ c n) (h : n ≠ 0)
    {b : Cochain (Sheet c) G} (t : Closed b) : Exact b :=
  cylinder_exact diamond_shrinks p h t

end Jones.Arborescent.Pillow.Geometry.Alexander
