import ArborescentTopology.FiniteKnots

/-!
# Ambient permutations of three rational boxes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Extremal

open Ball SumBall Screen Three
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

def montesinos (x y z : V) := numerator (join (slope x) (slope y)) (slope z)

theorem shift_fixed (k x : V) : action M.one k (slope x) = slope x := by
  rw [action_slope M.one _ _ (by decide)]
  simp [M.act, M.one]

/-- Transferring a horizontal flip through the closing sphere reverses
the two boxes on one side. All three translations disappear on slopes. -/
theorem reverse_boxes (x y z : V) :
    Ambient (montesinos x y z) (montesinos y x z) := by
  let k := shiftBy true false
  let g : M.Marking := ⟨M.one,k⟩
  have t := transfer (join (slope x) (slope y)) (slope z) g (by decide)
  change Ambient (numerator (action M.one k (join (slope x) (slope y))) _)
    (numerator _ (action (opposite g).linearPart (opposite g).offset (slope z))) at t
  have e := Insertion.flip_attach true false true (slope x) (slope y)
  rw [shift_fixed,shift_fixed] at e
  change action M.one k (join (slope x) (slope y)) = join (slope y) (slope x) at e
  rw [e,opposite_part,show g.linearPart.adj = M.one by rfl,shift_fixed] at t
  exact t.symm

def Signed (e : ℤ) := montesinos ⟨2,-e⟩ ⟨3,e⟩ ⟨5,e⟩

def Normal (x y z : V) := ∃ e, V.UnitVal e ∧ Ambient (montesinos x y z) (Signed e)

variable {x y z : V}

theorem Normal.rotate (a : Normal y z x) : Normal x y z := by
  obtain ⟨e,u,f⟩ := a
  exact ⟨e,u,(SumBall.cycle ..).trans f⟩

theorem Normal.reverse (a : Normal y x z) : Normal x y z := by
  obtain ⟨e,u,f⟩ := a
  exact ⟨e,u,(reverse_boxes ..).trans f⟩

theorem shifts (e : ℤ) (h : x.pair (y.sum z) = e)
    (l : x.q = 2) (m : y.q = 3) (r : z.q = 5) :
    ∃ i j k : ℤ, i+j+k = 0 ∧ x.shift j = ⟨2,-e⟩ ∧ y.shift k = ⟨3,e⟩ ∧ z.shift i = ⟨5,e⟩ := by
  simp only [V.sum,V.pair,l,m,r] at h
  refine ⟨(e-z.p)/5,(-e-x.p)/2,(e-y.p)/3,?_⟩
  simp only [V.shift,l,m,r,V.mk.injEq,true_and]
  omega

structure Boxes (x y z : V) : Prop where
  left : Collared (slope x)
  mid : Collared (slope y)
  right : Collared (slope z)
  unit : V.UnitVal (x.pair (y.sum z))

namespace Boxes

theorem rotate (p : Boxes x y z) : Boxes y z x :=
  ⟨p.mid,p.right,p.left,by rw [← V.rotate_pair]; exact p.unit⟩

theorem reverse (p : Boxes x y z) : Boxes y x z := by
  refine ⟨p.mid,p.left,p.right,?_⟩
  have e : y.pair (x.sum z) = x.pair (y.sum z) := by
    unfold V.pair V.sum
    dsimp
    ring
  rw [e]
  exact p.unit

theorem sorted (p : Boxes x y z) (l : x.q = 2) (m : y.q = 3) (r : z.q = 5) : Normal x y z := by
  obtain ⟨i,j,k,h,a,b,c⟩ := shifts _ rfl l m r
  have t := Redraw.balanced_closure p.left p.mid (slope z) i j k h
  simp only [action_slope _ _ _ (Redraw.twist_det _),Raw.shift_action,a,b,c] at t
  exact ⟨_,p.unit,t⟩

theorem normalize (p : Boxes x y z)
    (a : x.q = 2 ∨ y.q = 2 ∨ z.q = 2)
    (b : x.q = 3 ∨ y.q = 3 ∨ z.q = 3)
    (c : x.q = 5 ∨ y.q = 5 ∨ z.q = 5) : Normal x y z := by
  have d : x.q = 2 ∧ y.q = 3 ∧ z.q = 5 ∨ y.q = 2 ∧ z.q = 3 ∧ x.q = 5 ∨
      z.q = 2 ∧ x.q = 3 ∧ y.q = 5 ∨ y.q = 2 ∧ x.q = 3 ∧ z.q = 5 ∨
      x.q = 2 ∧ z.q = 3 ∧ y.q = 5 ∨ z.q = 2 ∧ y.q = 3 ∧ x.q = 5 := by grind only
  rcases d with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
  · exact p.sorted i j k
  · exact (p.rotate.sorted i j k).rotate
  · exact (p.rotate.rotate.sorted i j k).rotate.rotate
  · exact (p.reverse.sorted i j k).reverse
  · exact (p.reverse.rotate.sorted i j k).rotate.reverse
  · exact (p.reverse.rotate.rotate.sorted i j k).rotate.rotate.reverse

end Boxes

end Jones.Arborescent.Pillow.Geometry.Extremal
