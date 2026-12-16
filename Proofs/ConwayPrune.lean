import Proofs.ConwayReroot

/-!
Absorbing an integral leaf and cutting off an infinite leaf are
operations on expressions. Both preserve the determinant condition.
Curvature is transported in the first case and additive in the second.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

def infBox := Expr.turn (.turn (.turn .flat))

theorem at_inf : infBox.col = I := by
  apply eqC <;> decide +kernel

inductive Wind : Int → Expr → Expr → Prop
  | start {d} : Wind 0 d d
  | down {n d e} : Wind n d e → Wind (n+1) d (.down e)
  | back {n d e} : Wind n d e → Wind (n-1) d (.back e)

variable {n : Int} {F G : C → C} {x y z a b : Expr}

theorem Powers.wind (p : Powers n F G) (d : Expr) :
    ∃ e, Wind n d e ∧ e.col = F d.col := by
  induction p with
  | start => exact ⟨_,.start,rfl⟩
  | forward _ i => obtain ⟨e,j,k⟩ := i; exact ⟨_,.down j,congrArg D k⟩
  | reverse _ i => obtain ⟨e,j,k⟩ := i; exact ⟨_,.back j,congrArg B k⟩

theorem Wind.forks (p : Wind n x y) : y.forks = x.forks := by
  induction p with
  | start => rfl
  | down _ i | back _ i => exact i

theorem absorb (p : z.box) (q : z.vec.q.natAbs = 1) (h : Det (join x.col y.col) z.col) :
    ∃ d, Wind (z.vec.p*z.vec.q) x d ∧ Det d.col y.col ∧
      K (join x.col y.col) z.col = K d.col y.col := by
  let m := z.vec.p*z.vec.q
  obtain ⟨F,G,w⟩ := powers (-m)
  obtain ⟨d,u,j⟩ := w.flip.wind x
  rw [Int.neg_neg] at u
  have t : (F z.col).b.c = 0 := by
    rw [(w.coords z.col).2,z.atVec.1,z.atVec.2]
    have eq : z.vec.q = 1 ∨ z.vec.q = -1 := by omega
    unfold m
    rcases eq with e|e <;> rw [e] <;> grind
  obtain ⟨g,b⟩ := (w.rat (Expr.rational p)).axis t
  have e : F z.col = scale (F z.col).a H := by rw [scale_H,← b]
  have r := (w.flip.triple x.col y.col z.col).symm
  rw [← j,e,commute _ (scale _ _),pair_phase,commute H,slide d.col y.col H,add_comm y.col H,addH] at r
  refine ⟨d,u,?_,?_⟩
  · unfold Det at h ⊢
    rw [r] at h
    have := g.1
    simp only [mul] at h; grind
  · unfold K; rw [r,kappa_mul,g.2]
    have := g.1; grind

theorem inf_product (x y : C) :
    pair (join x y) I = mul (pair x I) (pair y I) := by
  apply eqJ <;> simp only [I,vertical,pair,join,mul,add,shift,neg] <;> grind

theorem inf_det (h : Det (join x.col y.col) I) : Det x.col I ∧ Det y.col I := by
  have t := ((x.atVec.sum y.atVec).unit (show At I ⟨0,1⟩ by constructor <;> decide +kernel)).mp h
  simp [V.UnitVal,V.sum,V.pair] at t
  have a := unit_factor t
  rw [Int.mul_comm] at t
  have b := unit_factor t
  have f : At I ⟨0,1⟩ := by constructor <;> decide +kernel
  rw [x.atVec.unit f,y.atVec.unit f]
  simpa [V.UnitVal,V.pair] using And.intro a b

theorem separate (p : z.box) (q : z.vec.q = 0) (h : Det (join x.col y.col) z.col) :
    Det x.col infBox.col ∧ Det y.col infBox.col ∧
    K (join x.col y.col) z.col = K x.col infBox.col + K y.col infBox.col := by
  obtain ⟨g,b⟩ := (Expr.rational p).infinity (by rw [z.atVec.1,q]; decide +kernel)
  have e : z.col = scale z.col.b I := by rw [scale_I,← b]
  have d := h.symm
  rw [e] at d
  obtain ⟨a,c⟩ := inf_det (det_scale g d).symm
  rw [at_inf]
  refine ⟨a,c,?_⟩
  rw [K_symm,e,K_scale g,K_symm]
  unfold K; unfold Det at a c
  rw [inf_product,kappa_mul]
  grind

end Jones.Arborescent.Raw
