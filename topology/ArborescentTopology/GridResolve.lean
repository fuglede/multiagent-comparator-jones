import ArborescentTopology.GridSwitches

/-!
# Reducing arbitrary changes on a fixed shadow to single crossing switches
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

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable [NeZero N] {n : ℕ} {c f : Cell N → Bool} {L : List (Cell N)}

theorem reading_agrees (P : Index N → Space) (S : Set Bool)
    (q : ∀ i j, Hit P i j → c (i,j) = f (i,j)) : reading P S c = reading P S f := by
  unfold reading
  congr 1
  funext a
  exact q _ _ a.prop.2.2

theorem data_agrees (v : 1 < N) (p : Generic P)
    (q : ∀ i j, Hit P i j → c (i,j) = f (i,j)) : data v p c = data v p f := by
  unfold data
  congr 1
  · exact reading_agrees _ _ q
  exact funext fun _ => reading_agrees _ _ q

theorem cube_agrees (v : 1 < N) (p : Generic P)
    (q : ∀ i j, Hit P i j → (i,j) ∉ L → c (i,j) = f (i,j)) :
    Compare n L.length (cube v p c L) (cube v p f L) := by
  apply Compare.localChange
  intro s t
  have g : cube v p c L s = cube v p f L s := by
    refine data_agrees v p ?_
    intro i j k
    by_cases w : (i,j) ∈ L
    · exact resolve_at _ _ _ t w
    rw [resolve_off _ _ _ w,resolve_off _ _ _ w,q _ _ k w]
  rw [g]
  exact .refl _

def Mixes {α : Type} (c f g : α → Bool) := ∀ i, g i = c i ∨ g i = f i

theorem compare_switches (v : 1 < N) (p : Generic P)
    (h : ∀ (g : Cell N → Bool), Mixes c f g → ∀ i j, Hit P i j → (i,j) ∉ L →
      c (i,j) ≠ f (i,j) →
      Compare n L.length (cube v p (Function.update g (i,j) true) L)
        (cube v p (Function.update g (i,j) false) L)) :
    Compare n L.length (cube v p c L) (cube v p f L) := by
  let change := fun A : Set (Cell N) => fun y => if y ∈ A then f y else c y
  have k (A : Set (Cell N)) (t : A.Finite) :
      Compare n L.length (cube v p c L) (cube v p (change A) L) := by
    induction A,t using Set.Finite.induction_on with
    | empty => exact cube_agrees v p (by simp [change])
    | @insert y A u _ ih =>
      apply Compare.trans ih
      rcases y with ⟨i,j⟩
      by_cases a : Hit P i j ∧ (i,j) ∉ L ∧ c (i,j) ≠ f (i,j)
      · have q := h (change A) (by intro y;unfold change;split <;> simp) _ _ a.1 a.2.1 a.2.2
        have r : change (Insert.insert (i,j) A) =
            Function.update (change A) (i,j) (f (i,j)) := by
          ext1 y
          by_cases l : y = (i,j) <;> simp [change,l]
        have e : change A = Function.update (change A) (i,j) (c (i,j)) := by
          ext1 y
          by_cases l : y = (i,j) <;> simp [change,l,u]
        rw [r]
        rw [show cube v p (change A) L = cube v p (Function.update (change A) (i,j) (c (i,j))) L
          from congrArg (fun g => cube v p g L) e]
        have d := a.2.2
        cases y : c (i,j) <;> cases w : f (i,j) <;> simp [y,w] at d
        · exact .symm q
        exact q
      apply cube_agrees v p
      intro r s l m
      by_cases eq : (r,s) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have b : c (r,s) = f (r,s) := by by_contra x;exact a ⟨l,m,x⟩
        simp [change,b]
      simp [change,eq]
  simpa only [show change univ = f by ext1;simp [change]] using k _ finite_univ

theorem cube_top (v : 1 < N) (p : Generic P) (c f : Cell N → Bool) (a : n ≤ L.length+1) :
    Compare n L.length (cube v p c L) (cube v p f L) :=
  compare_switches v p fun g _ i j _ _ _ => switch_top v p g L (i,j) a

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
