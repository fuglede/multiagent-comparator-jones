import ArborescentTopology.CirclePeriods

/-!
# Restriction to the two boundary annuli and change of torus chart
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch SumBall

variable {G : Type} [AddCommGroup G]
variable {c : Cochain Torus G} {a b : G}

def strip (i : Bool) (z : I × ℝ) : Plane := (position i (2*z.1.val-1),z.2)

theorem strip_continuous (i : Bool) : Continuous (strip i) := by
  unfold strip position
  cases i <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop

theorem Row.belt_period (p : Row c a b) (i : Bool) : Circ (pull c (belt i)) b := by
  obtain ⟨F,u,m⟩ := p
  refine ⟨_,u.pullback (strip_continuous i),?_⟩
  intro x t k
  simpa [strip,period] using m (strip i (x,t)) ⟨0,k⟩

theorem Row.chart (p : Row c a b) (g : M.Marking) : Row (pull c (lift g))
    (g.linearPart.a • a + g.linearPart.c • b)
    (g.linearPart.b • a + g.linearPart.d • b) := by
  obtain ⟨F,u,m⟩ := p
  have v := u.pullback (show Continuous (affine (R := ℝ) g) by unfold affine shift linear; fun_prop)
  rw [show pull (pull c wrap) (affine g) = pull (pull c (lift g)) wrap by
    funext x y; simp [pull,lift_wrap]] at v
  refine ⟨_,v,?_⟩
  intro z k
  simp only [Function.comp_apply,(equivariant g z k).1,m,M.act,add_zsmul,zsmul_add,
    ← mul_zsmul,mul_comm k.q,mul_comm k.p]
  abel

theorem Row.reflect (p : Row c a b) : Row (pull c seam) (-a) b := by
  change Row (pull c (lift reflection)) _ _
  simpa [reflection] using p.chart reflection

theorem Row.congr {d : Cochain Torus G} (p : Row c a b) (h : Exact (d-c)) : Row d a b := by
  obtain ⟨F,u,m⟩ := p
  obtain ⟨H,t,n⟩ := Row.of_exact h
  have w := t.add u
  rw [show pull (d-c) wrap + pull c wrap = pull d wrap by
    funext x y; simp [pull]] at w
  refine ⟨_,w,?_⟩
  intro z k
  simp [m,n,add_assoc]

end Jones.Arborescent.Pillow.Geometry.Periods
