import ArborescentTopology.CutCounts

/-!
# Replacing every spherical triple, independently of assigned vertex curvatures
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly
open Trimming (Trim Cut)

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ}
    {ρ : Marks} {s : Forest} {p : Picture s}

open Redraw Screen
open Trimming (Capped)
open Stability (strip)
variable {v : Tree.Vertex} {t : Forest} {A B : Set Ball} {x y : Expr}

theorem spherical_le (s : Forest) : sphericalCount s ≤ components s := by
  have := finite_components s
  rw [← card_components]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem no_strip (q : Picture s) (h : sphericalCount s = 0) : strip s = s := by
  induction q with
  | empty | split => rfl
  | @single v a b c d =>
    have u : ¬ (v.l = 1 ∧ v.k = 48) := by
      intro r
      have l := (Trimming.pin (.single a b c d) r).1
      have : 0 < sphericalCount (.single v) := spherical_pos.mpr ⟨(),l⟩
      omega
    rw [Stability.strip,ite_eq_right u]
  | sum _ _ l r =>
    rw [spherical_sum] at h
    rw [Stability.strip,l (by omega),r (by omega)]

def FullCut (K : Set RoundThree) (s : Forest) :=
  ∃ (A : Set Ball) (n : ℤ), Collared A ∧ Draws A n ∧
    Trim K (closeCap A) (sphericalCount s) ∧ n ≤ (strip s).score.cost

theorem FullCut.combine (a : FullCut L s) (b : FullCut M t) (h : Cut K L M) :
    FullCut K (.sum s t) := by
  obtain ⟨A,i,c,p,x,e⟩ := a
  obtain ⟨B,j,f,q,y,g⟩ := b
  refine ⟨join A B,i+j,c.sum f,p.sum q,?_,add_le_add e g⟩
  rw [spherical_sum,Nat.cast_add]
  exact .pair h ⟨A,B,i,j,c,f,p,q,ambient_refl _,rfl,rfl⟩ x y

theorem FullCut.keep (a : Capped K s) (h : sphericalCount s = 0) : FullCut K s := by
  obtain ⟨_,q,_⟩ := id a
  have u := no_strip q h
  obtain ⟨A,n,c,b,t,e⟩ := a.keep u
  rw [Trimming.removed,u,sub_self] at t
  exact ⟨A,n,c,b,by rw [h];exact t,e⟩

theorem FullCut.drop {q : Picture (.single v)} (u : Trace ρ x y q)
    (a : Placed join x A) (b : Placed join y B)
    (e : Ambient K (Three.round '' numerator A B)) (h : 0 < sphericalCount (.single v)) :
    FullCut K (.single v) := by
  have z := spherical_le (.single v)
  rw [components] at z
  obtain ⟨_,w⟩ := spherical_pos.mp h
  refine ⟨Ball.flat,0,collared_flat,Trimming.zero,?_,?_⟩
  · rw [show sphericalCount (.single v) = 1 by omega,Nat.cast_one]
    exact .discard (single_signed u a b e rfl w) Trimming.empty
  cases q with
  | single f l m n =>
    rw [Stability.strip]
    split
    · exact le_rfl
    change 0 ≤ v.a+v.b+v.c
    omega

theorem full_cut (a : Capped K s) : FullCut K s := by
  induction s generalizing K with
  | empty | split =>
    apply FullCut.keep a
    by_contra z
    obtain ⟨i,u⟩ := spherical_pos.mp (Nat.pos_of_ne_zero z)
    first | exact Empty.elim i | exact False.elim u
  | single v =>
    by_cases h : sphericalCount (.single v) = 0
    · exact FullCut.keep a h
    obtain ⟨_,_,_,_,t,b,e⟩ := a
    exact FullCut.drop t b infinity e (Nat.pos_of_ne_zero h)
  | sum s t ih jh =>
    obtain ⟨_,_,_,_,u,b,e⟩ := a
    obtain ⟨L,M,v,l,r⟩ := Trimming.first_cut u b infinity e rfl
    exact (ih l).combine (jh r) v

theorem full_replacement (P : Presentation K) (h : Trace ρ P.left.raw P.right.raw p) :
    ∃ (J : Set RoundThree) (Q : Presentation J), Trim K J (sphericalCount s) ∧
      (sphericalCount s = 0 → J = K) ∧
      (Q.left.count:ℤ)+Q.right.count ≤ (strip s).score.cost := by
  by_cases z : sphericalCount s = 0
  · obtain ⟨_,i,w,u⟩ := p.draw ⟨0,0⟩ ⟨0,0⟩
    obtain ⟨Q,f,_,_⟩ := trace_projection P h w
    exact ⟨K,Q,by rw [z];exact .keep (ambient_refl _),fun _ => rfl,
      by rw [no_strip p z,f];exact u⟩
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  have e := P.realizes.trans ((numerator_relative l r).symm.transport Three.round)
  have f : FullCut K s := by
    cases s with
    | empty | split =>
      obtain ⟨i,u⟩ := spherical_pos.mp (Nat.pos_of_ne_zero z)
      first | exact Empty.elim i | exact False.elim u
    | single => exact FullCut.drop h a b e (Nat.pos_of_ne_zero z)
    | sum =>
      obtain ⟨L,M,v,l,r⟩ := Trimming.first_cut h a b e rfl
      exact (full_cut l).combine (full_cut r) v
  obtain ⟨D,i,_,w,t,u⟩ := f
  obtain ⟨Q,y⟩ := (Trimming.capped w).presentation (ambient_refl _)
  exact ⟨_,Q,t,fun m => (z m).elim,y.le.trans u⟩

end Jones.Arborescent.Pillow.Geometry.Direct
