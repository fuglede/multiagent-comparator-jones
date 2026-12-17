import ArborescentTopology.GridFibers

/-!
# Parameter values for the horizontal and vertical visits to each crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

variable {S : Set Bool} {x y z : ℝ}

def legTime (h : withinLeg x y z) : ℝ := h.position.choose

theorem legTime_spec (h : withinLeg x y z) :
    legTime h ∈ Ioo (0:ℝ) 1 ∧ along x y (legTime h) = z := h.position.choose_spec

def early (h : withinLeg x y z) : I :=
  ⟨legTime h/2,by obtain ⟨b,c⟩ := (legTime_spec h).1;constructor <;> linarith⟩

def late (h : withinLeg x y z) : I :=
  ⟨(1+legTime h)/2,by obtain ⟨b,c⟩ := (legTime_spec h).1;constructor <;> linarith⟩

theorem early_spec (h : withinLeg x y z) :
    0 < (early h : ℝ) ∧ 2*(early h : ℝ) < 1 ∧ 2*(early h : ℝ) = legTime h := by
  obtain ⟨b,c⟩ := (legTime_spec h).1
  dsimp [early]
  exact ⟨by linarith,by linarith,by ring⟩

theorem late_spec (h : withinLeg x y z) :
    1 < 2*(late h : ℝ) ∧ (late h : ℝ) < 1 ∧ 2*(late h : ℝ)-1 = legTime h := by
  obtain ⟨b,c⟩ := (legTime_spec h).1
  dsimp [late]
  exact ⟨by linarith,by linarith,by ring⟩

theorem Hit.early_route (h : Hit P i j) (w : Spacing P d) :
    route P d i (early h.1) = (point P i j,(P i).2) := by
  have a : firstHalf (early h.1) := (early_spec h.1).2.1.le
  have v : row P i (early h.1) = (P j).1.1 := by
    rw [row,min_eq_left a,(early_spec h.1).2.2,(legTime_spec h.1).2]
  rw [route,v,col_first a,depth_before w h.indices.2.1.symm]
  rfl

theorem Hit.late_route (h : Hit P i j) (d : ℝ) :
    route P d (pred j) (late h.2) = (point P i j,(P j).2) := by
  have a : lastHalf (late h.2) := (late_spec h.2).1.le
  have v : column P (pred j) (late h.2) = (P i).1.2 := by
    rw [column,max_eq_left (sub_nonneg.mpr a),(late_spec h.2).2.2,succ_pred,(legTime_spec h.2).2]
  rw [route,v,row_last a,depth_last,succ_pred]
  rfl

abbrev Cross (P : Index N → Space) (S : Set Bool) := ↥(hits P S)

def visit (a : Cross P S × Bool) : Source :=
  if a.2 then piece (pred a.1.val.2) (late a.1.prop.2.2.2)
  else piece a.1.val.1 (early a.1.prop.2.2.1)

def atIndex (a : Cross P S × Bool) := if a.2 then a.1.val.2 else a.1.val.1

theorem visit_side (a : Cross P S × Bool) : (visit a).1 = (atIndex a).1 ∧ (visit a).1 ∈ S := by
  rcases a with ⟨h,_|_⟩
  · exact ⟨rfl,h.prop.1⟩
  exact ⟨rfl,h.prop.2.1⟩

theorem visit_eq [NeZero N] (v : 1 < N) (w : Spacing P d) (a : Cross P S × Bool) :
    polygon P d (visit a) = (point P a.1.val.1 a.1.val.2,(P (atIndex a)).2) := by
  rcases a with ⟨h,_|_⟩
  · exact (polygon_piece v w _ _).trans (Hit.early_route h.prop.2.2 w)
  exact (polygon_piece v w _ _).trans (Hit.late_route h.prop.2.2 d)

theorem visit_inj [NeZero N] (v : 1 < N) (p : Generic P) (S : Set Bool) :
    Function.Injective (visit (P:=P) (S:=S)) := by
  obtain ⟨d,w⟩ := p.spacing
  rintro ⟨a,b⟩ ⟨c,k⟩ e
  have t := congrArg (polygon P d) e
  rw [visit_eq v w,visit_eq v w] at t
  have f : a = c := Subtype.ext (point_injective p (congrArg Prod.fst t))
  subst c
  have g : atIndex (a,b) = atIndex (a,k) := by
    by_contra r
    have d := congrArg Prod.snd t
    exact (p r).2.2 d
  have q := (Hit.indices a.prop.2.2).1
  cases b <;> cases k <;> simp [atIndex,q,Ne.symm q] at g ⊢

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
