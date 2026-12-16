import ArborescentTopology.SolidWall

/-!
# Affine torus lifts including the full offset and the reflecting gluing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

def lift (g : M.Marking) := wrap ∘ affine g ∘ Function.surjInv wrap_quotient.surjective

theorem lift_wrap (g : M.Marking) (z : Plane) :
    lift g (wrap z) = wrap (affine g z) := by
  obtain ⟨k,e⟩ := wrap_eq.mp (Function.rightInverse_surjInv wrap_quotient.surjective (wrap z))
  rw [lift,Function.comp_apply,Function.comp_apply,e,(equivariant g z k).1,wrap_period]

theorem lift_continuous (g : M.Marking) : Continuous (lift g) := by
  apply wrap_quotient.isQuotientMap.continuous_iff.mpr
  rw [show lift g ∘ wrap = wrap ∘ affine g from funext (lift_wrap g)]
  exact wrap_quotient.continuous.comp (by unfold affine shift linear; fun_prop)

theorem lift_forget (g : M.Marking) (x : Torus) :
    forget (lift g x) = onSphere g (forget x) := by
  obtain ⟨z,rfl⟩ := wrap_quotient.surjective x
  rw [lift_wrap,forget_wrap,forget_wrap]
  rfl

theorem lift_neg (g : M.Marking) (x : Torus) : lift g (-x) = -lift g x := by
  obtain ⟨z,rfl⟩ := wrap_quotient.surjective x
  rw [← wrap_neg,lift_wrap,lift_wrap,← wrap_neg]
  apply wrap_eq.mpr
  have e := (equivariant g z ⟨0,0⟩).2
  rw [show period (neg z) ⟨0,0⟩ = neg z by simp [period]] at e
  exact ⟨_,e⟩

theorem lift_comp (g h : M.Marking) (x : Torus) :
    lift g (lift h x) = lift (compose g h) x := by
  obtain ⟨z,rfl⟩ := wrap_quotient.surjective x
  rw [lift_wrap,lift_wrap,lift_wrap,compose_act]

theorem lift_id (x : Torus) : lift ⟨M.one,⟨0,0⟩⟩ x = x := by
  obtain ⟨z,rfl⟩ := wrap_quotient.surjective x
  simp [lift_wrap,affine,linear,shift,M.one]

theorem compose_undo {g : M.Marking} (h : g.linearPart.det = 1) :
    compose g (undoMark g) = ⟨M.one, ⟨0, 0⟩⟩ := by
  unfold M.det at h
  simp only [compose,undoMark,M.Marking.mk.injEq,M.mul,M.inv,M.one,M.mk.injEq,
    M.plus,M.act,V.sign,V.mk.injEq]
  grind

def rechart (g : M.Marking) (h : g.linearPart.det = 1) : Torus ≃ₜ Torus where
  toFun := lift g
  invFun := lift (undoMark g)
  left_inv x := by rw [lift_comp,undo_compose h,lift_id]
  right_inv x := by rw [lift_comp,compose_undo h,lift_id]
  continuous_toFun := lift_continuous _
  continuous_invFun := lift_continuous _

theorem lift_reflection (u v : ℝ) :
    lift reflection (phase u,phase v) = (phase (1-u),phase v) := by
  change lift reflection (wrap (u,v)) = wrap (1-u,v)
  rw [lift_wrap]
  simp [reflection,affine,shift,linear,sub_eq_add_neg,add_comm]

def seam : Torus ≃ₜ Torus where
  toFun := lift reflection
  invFun := lift reflection
  left_inv x := by rw [lift_comp]; exact lift_id x
  right_inv x := by rw [lift_comp]; exact lift_id x
  continuous_toFun := lift_continuous _
  continuous_invFun := lift_continuous _

def line (d k : V) (t : ℝ) := wrap (t*d.q+k.q,t*d.p+k.p)

theorem line_project (d k t) : forget (line d k t) = along d k t := forget_wrap _

theorem lift_line (g : M.Marking) (d k : V) (t : ℝ) :
    lift g (line d k t) = line (g.linearPart.act d) (g.move k) t := by
  rw [line,lift_wrap,line]
  apply congrArg wrap
  simp only [affine,shift,linear,M.Marking.move,M.plus,M.act,Prod.mk.injEq]
  push_cast
  constructor <;> ring

theorem line_period (d k : V) (t : ℝ) : line d k (t+2) = line d k t := by
  apply wrap_eq.mpr
  exact ⟨d,by simp only [Prod.mk.injEq,period];constructor <;> ring⟩

end Jones.Arborescent.Pillow.Geometry.Branched
