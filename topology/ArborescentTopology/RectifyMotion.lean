import ArborescentTopology.RectifyAdjust
import ArborescentTopology.BendTurn

/-!
# Equivariant motion of the fundamental squares and its inverse
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

variable {H K : Plane ≃ₜ Plane} {x y : Plane} {t : I}

variable {d u : I × Torus → Plane}


def move (d : I × Torus → Plane) (t : I) (x : Plane) := x + d (t,wrap x)

theorem Adjust.motion (a : Adjust H d) :
    Continuous (fun z : I × Plane => move d z.1 z.2) :=
  continuous_snd.add (a.cont.comp
    (continuous_fst.prodMk (wrap_quotient.continuous.comp continuous_snd)))

theorem move_period (d : I × Torus → Plane) (t : I) (x : Plane) (k : V) :
    move d t (period x k) = period (move d t x) k := by
  rw [move,wrap_period,move]
  ext <;> simp [period] <;> ring

theorem Adjust.scaled (a : Adjust H d) (t : I) (k : x ∈ cell) :
    move d t (t.val • x) = t.val • H x := by
  rw [move,a.patch t x k,correction,smul_sub,add_sub_cancel]

theorem Adjust.off (a : Adjust H d) (k : wrap x ∉ patchAt t) : move d t x = x := by
  rw [move,a.fixed (t,wrap x) k,add_zero]

theorem Adjust.cancel (a : Adjust H d) (b : Adjust H.symm u) (p : Framed H)
    (t : I) (x : Plane) : move u t (move d t x) = x := by
  by_cases k : wrap x ∈ patchAt t
  · obtain ⟨y,l,m⟩ := k
    obtain ⟨v,j,rfl⟩ := unscale l
    obtain ⟨k,rfl⟩ := wrap_eq.mp m.symm
    rw [move_period,a.scaled _ (core_cell j),move_period,b.scaled _ (p.cell_map (core_cell j)),
      H.symm_apply_apply]
  rw [a.off k,b.off k]

theorem cell_rep (x : Plane) : ∃ y ∈ cell, ∃ k, x = period y k := by
  have coord (t : ℝ) : ∃ s ∈ Icc (0:ℝ) 2, phase s = phase t := by
    let r := AddCircle.equivIco (2:ℝ) 0 (phase t)
    exact ⟨r.val,⟨r.prop.1,by simpa using r.prop.2.le⟩,AddCircle.coe_equivIco⟩
  obtain ⟨u,h,i⟩ := coord x.1
  obtain ⟨v,j,k⟩ := coord x.2
  exact ⟨(u,v),⟨h,j⟩,wrap_eq.mp (Prod.ext i.symm k.symm)⟩

theorem Adjust.first (a : Adjust H d) (x : Plane) : move d 0 x = x := by
  apply a.off
  rintro ⟨z,k,-⟩
  simpa using k.1.1.trans k.1.2

theorem Adjust.last (a : Adjust H d) (p : Framed H) (x : Plane) : move d 1 x = H x := by
  obtain ⟨y,k,j,rfl⟩ := cell_rep x
  have r := a.scaled 1 k
  simp only [(show (1:I).val = (1:ℝ) from rfl),one_smul] at r
  rw [move_period,r,p.toCommutes]

theorem Framed.straight (p : Framed H) : Straight H := by
  obtain ⟨d,a⟩ := p.adjust
  obtain ⟨u,b⟩ := p.inverse.adjust
  let A := Bend.motion (move d) (move u) a.motion b.motion (a.cancel b p)
    (b.cancel a p.inverse)
  exact ⟨A,move_period d,a.first,Homeomorph.ext (a.last p)⟩

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
