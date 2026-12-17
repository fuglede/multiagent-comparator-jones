import ArborescentTopology.TorusCurve

/-!
# Simultaneous longitude coordinates on the two rational solid tori
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch
variable {x y : Expr}

theorem rational_axis (p : x.box) :
    ∃ (e : (piece x).X ≃ₜ Solid) (f : Torus ≃ₜ Torus),
      (∀ t, e ((piece x).cover.port t) = wall (f t)) ∧
      ∀ a b, (f (phase a,phase b)).2 = phase (-(x.vec.p:ℝ)*a+x.vec.q*b) := by
  let g : M.Marking := ⟨(Ball.read x p).val,⟨0,0⟩⟩
  have t : g.linearPart.det = 1 := (Ball.read x p).unimodular
  have r : g.linearPart.act ⟨1,0⟩ = x.vec := Ball.read_vec _ _
  obtain ⟨B,h,u⟩ := marked_cap g t
  have j : Ball.Relative (place x) (Ball.slope (g.linearPart.act ⟨1,0⟩)) := by
    rw [r,(placed x).rational_eq p]
    exact .refl _
  obtain ⟨e,_,v⟩ := Comparison.relative (axial x) h j
  refine ⟨e,(rechart g t).symm,fun z => (v z).trans (congrFun u z),?_⟩
  intro a b
  change (lift (undoMark g) (wrap (a,b))).2 = _
  rw [lift_wrap,← r]
  simp [undoMark,M.inv,M.act,V.sign,wrap,affine,shift,linear,g]

theorem solid_coordinates (p : x.box) (g : Torus ≃ₜ Torus) (u : Angle ≃ₜ Angle)
    (k : ∀ a b, (g (phase a,phase b)).2 = u (phase (-(x.vec.p:ℝ)*a+x.vec.q*b))) :
    ∃ e : (piece x).X ≃ₜ Solid, ∀ t, e ((piece x).cover.port t) = wall (g t) := by
  obtain ⟨e,f,h,v⟩ := rational_axis p
  have a (t) : ((f.symm.trans g) t).2 = u t.2 := by
    obtain ⟨z,rfl⟩ := f.surjective t
    obtain ⟨⟨r,s⟩,rfl⟩ := wrap_quotient.surjective z
    change (g (f.symm (f (phase r,phase s)))).2 = u (f (phase r,phase s)).2
    rw [Homeomorph.symm_apply_apply,k,v]
  obtain ⟨m,r,_⟩ := extend_fibre _ _ a
  refine ⟨e.trans m,fun t => ?_⟩
  change m (e _) = _
  rw [h,r]
  change wall (g (f.symm (f t))) = _
  rw [Homeomorph.symm_apply_apply]

def axes (x y : V) : M.Marking := ⟨⟨-x.p,x.q,y.p,y.q⟩,⟨0,0⟩⟩

theorem axes_chart {x y : V} (h : V.UnitVal (x.pair y)) :
    ∃ g : Torus ≃ₜ Torus, ∀ a b,
      g (phase a,phase b) =
        (phase (-(x.p:ℝ)*a+x.q*b),phase ((y.p:ℝ)*a+y.q*b)) := by
  have t : (axes x y).linearPart.det = -(x.pair y) := by
    simp [axes,M.det,V.pair]
    ring
  have m : ∃ g : Torus ≃ₜ Torus, ⇑g = lift (axes x y) := by
    rcases h with l|l
    · obtain ⟨k,u,v⟩ := Graph.reverse_chart (axes x y) (by rw [t,l])
      exact ⟨seam.trans (rechart k u),v.symm⟩
    exact ⟨rechart (axes x y) (by rw [t,l,neg_neg]),rfl⟩
  obtain ⟨g,f⟩ := m
  refine ⟨g,fun a b => ?_⟩
  rw [f]
  change lift _ (wrap (a,b)) = _
  rw [lift_wrap]
  simp [axes,affine,shift,linear,wrap]

theorem rational_pair (a : x.box) (b : y.box) (h : V.UnitVal (x.vec.pair y.vec)) :
    ∃ (U : (piece x).X ≃ₜ Solid) (V : (piece y).X ≃ₜ Solid) (g : Torus ≃ₜ Torus),
      (∀ t, U ((piece x).cover.port t) = wall (exchange (g t))) ∧
      (∀ t, V ((piece y).cover.port (seam t)) = wall (g t)) ∧
      ∀ s, g (phase 0,phase s) = line ⟨x.vec.q,y.vec.q⟩ ⟨0,0⟩ s := by
  obtain ⟨g,k⟩ := axes_chart h
  obtain ⟨U,u⟩ := solid_coordinates a (g.trans exchange) (.refl _) (by
    intro v w
    change (g (phase v,phase w)).1 = _
    rw [k]
    rfl)
  obtain ⟨V,v⟩ := solid_coordinates b (seam.trans g) (Homeomorph.addRight (phase y.vec.p)) (by
    intro v w
    change (g (lift reflection (phase v,phase w))).2 = _
    rw [lift_reflection,k]
    change phase _ = phase (-(y.vec.p:ℝ)*v+y.vec.q*w+y.vec.p)
    apply congrArg phase
    ring)
  refine ⟨U,V,g,u,?_,?_⟩
  · intro t
    rw [v]
    exact congrArg (wall ∘ g) (seam.symm_apply_apply t)
  intro s
  rw [k]
  simp [line,wrap,mul_comm]

end Jones.Arborescent.Pillow.Geometry.Direct
