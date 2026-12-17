import ArborescentTopology.GridHits

/-!
# All projected double points, including after deleting a component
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

variable {S : Set Bool}

def sublink (P : Index N → Space) (d : ℝ) (S : Set Bool) :=
  {z : Space | ∃ i : Index N, i.1 ∈ S ∧ ∃ t, route P d i t = z}

def hits (P : Index N → Space) (S : Set Bool) :=
  {p : Index N × Index N | p.1.1 ∈ S ∧ p.2.1 ∈ S ∧ Hit P p.1 p.2}

theorem sublink_image [NeZero N] (v : 1 < N) (w : Spacing P d) (S : Set Bool) :
    sublink P d S = polygon P d '' {z : Source | z.1 ∈ S} := by
  ext z
  constructor
  · rintro ⟨i,g,t,rfl⟩
    exact ⟨piece i t,g,polygon_piece v w _ _⟩
  rintro ⟨y,h,rfl⟩
  obtain ⟨i,t,rfl⟩ := piece_surjective N y
  exact ⟨i,h,t,(polygon_piece v w _ _).symm⟩

theorem Hit.doubled (h : Hit P i j) (p : Generic P) (w : Spacing P d)
    (a : i.1 ∈ S) (b : j.1 ∈ S) : point P i j ∈ doubles Prod.fst (sublink P d S) := by
  obtain ⟨t,_,_,e⟩ := h.horizontal w
  obtain ⟨u,_,_,f⟩ := h.vertical d
  exact ⟨_,⟨i,a,t,e⟩,_,⟨pred j,b,u,f⟩,fun g => by have e := congrArg Prod.snd g;exact (p h.indices.1).2.2 e,rfl,rfl⟩

theorem hit_of_legs (p : Generic P) (w : Spacing P d) (a : firstHalf t) (b : lastHalf u)
    (z : route P d i t ≠ route P d j u) (e : (route P d i t).1 = (route P d j u).1) :
    Hit P i (succ j) ∧ (route P d i t).1 = point P i (succ j) := by
  have x : row P i t = (P (succ j)).1.1 :=
    (congrArg Prod.fst e).trans (row_last b _ _)
  have y : column P j u = (P i).1.2 :=
    (congrArg Prod.snd e.symm).trans (col_first a _ _)
  have m : depth P d i (P (succ j)).1.1 ≠ (P (succ j)).2 := by
    intro w
    apply z
    apply Prod.ext e
    change depth P d i (row P i t) = depth P d j (row P j u)
    rw [x,w,row_last b,depth_last]
  have k : i ≠ j := by rintro rfl;exact m (depth_last ..)
  have l : i ≠ succ j := by
    rintro rfl
    exact m (depth_before w (succ_injective.ne (Ne.symm k)))
  refine ⟨⟨?_,?_⟩,Prod.ext x (col_first a _ _)⟩
  · refine leg_of_box ?_ (p l).1 (p (succ_injective.ne k)).1
    rw [← x,row,min_eq_left a]
    exact along_box _ _ ⟨by linarith [t.prop.1],a⟩
  rw [pred_succ]
  refine leg_of_box ?_ (p (Ne.symm k)).2.1 (p (Ne.symm l)).2.1
  rw [← y,column,max_eq_left (sub_nonneg.mpr b)]
  exact along_box _ _ ⟨sub_nonneg.mpr b,by linarith [u.prop.2]⟩

theorem grid_doubles (v : 1 < N) (p : Generic P) (w : Spacing P d) (S : Set Bool) :
    doubles Prod.fst (sublink P d S) = Function.uncurry (point P) '' hits P S := by
  ext y
  constructor
  · rintro ⟨_,⟨i,l,t,rfl⟩,_,⟨j,r,u,rfl⟩,k,rfl,e⟩
    have x : row P j u = row P i t := congrArg Prod.fst e
    have a : column P j u = column P i t := congrArg Prod.snd e
    rcases split_halves t with b|b <;> rcases split_halves u with c|c
    · rw [col_first b,col_first c] at a
      have m : j = i := by by_contra g;exact (p g).2.1 a
      subst j
      exact (k (congrArg _ (first_inj v p c b x).symm)).elim
    · obtain ⟨h,f⟩ := hit_of_legs p w b c k e.symm
      exact ⟨(i,succ j),⟨l,r,h⟩,f.symm⟩
    · obtain ⟨h,f⟩ := hit_of_legs p w c b (Ne.symm k) e
      exact ⟨(j,succ i),⟨r,l,h⟩,f.symm.trans e⟩
    rw [row_last c,row_last b] at x
    have m : j = i := by by_contra g;exact (p (succ_injective.ne g)).1 x
    subst j
    exact (k (congrArg _ (last_inj v p c b a).symm)).elim
  rintro ⟨⟨i,j⟩,⟨a,b,c⟩,rfl⟩
  exact Hit.doubled c p w a b

theorem grid_count (v : 1 < N) (p : Generic P) (w : Spacing P d) (S : Set Bool) :
    (doubles Prod.fst (sublink P d S)).ncard = (hits P S).ncard := by
  rw [grid_doubles v p w,ncard_image_of_injective _ (point_injective p)]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
