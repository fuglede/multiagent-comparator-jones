import ArborescentTopology.LaurentOrders

/-!
# Skein relation and finite differences at arbitrary sets of crossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

variable [Fintype ι]

def value (A : List (Gate ι)) := (network ι A).value

theorem laurent (A : List (Gate ι)) : Laurent (value A) := Network.laurent _

theorem permute {A B : List (Gate ι)} (q : A.Perm B) (v : x ≠ 0) : value A x = value B x := by
  refine (laurent _).test (laurent _) ?_ v
  intro y α _ h
  unfold value
  rw [← Network.test _ h,← Network.test _ h,total_network,total_network]
  exact Finset.sum_congr rfl fun g _ => (q.map (Gate.cost y g)).prod_eq

theorem smoothing (A : List (Gate ι)) (s : Bool) (a b u v : ι) (k : x ≠ 0) :
    value (.crossing s a b u v :: A) x =
      parameter x s * value (.wire a v :: .wire b u :: A) x -
        (parameter x s)^2 * value (.wire a b :: .wire u v :: A) x := by
  refine (laurent _).test (((Laurent.parameter s).mul (laurent _)).sub
    (((Laurent.parameter s).pow 2).mul (laurent _))) ?_ k
  intro y α _ h
  unfold value
  rw [← Network.test _ h,← Network.test _ h,← Network.test _ h,total_crossing]

structure Site (ι : Type) where
  a : ι
  b : ι
  u : ι
  v : ι

def Site.over (p : Site ι) : Gate ι := .crossing true p.a p.b p.u p.v
def Site.under (p : Site ι) : Gate ι := .crossing false p.b p.a p.v p.u
def Site.along (p : Site ι) (A : List (Gate ι)) := Gate.wire p.a p.v :: .wire p.b p.u :: A
def Site.across (p : Site ι) (A : List (Gate ι)) := Gate.wire p.a p.b :: .wire p.u p.v :: A

theorem positive (p : Site ι) (A : List (Gate ι)) (v : x ≠ 0) :
    value (p.over :: A) x = x * value (p.along A) x - x^2 * value (p.across A) x :=
  smoothing A true _ _ _ _ v

theorem negative (p : Site ι) (A : List (Gate ι)) (v : x ≠ 0) :
    value (p.under :: A) x = x⁻¹ * value (p.along A) x - x⁻¹^2 * value (p.across A) x := by
  have t : value (p.under :: A) x = value (.crossing false p.a p.b p.u p.v :: A) x := by
    refine (laurent _).test (laurent _) ?_ v
    intro y α _ h
    unfold value
    rw [← Network.test _ h,← Network.test _ h,total_network,total_network]
    apply Finset.sum_congr rfl
    intro g _
    simp only [Site.under,weightList,List.map_cons,List.prod_cons,Gate.cost,box_eq]
    rw [swap]
  exact t.trans (smoothing A false _ _ _ _ v)

theorem skein (p : Site ι) (A : List (Gate ι)) (v : x ≠ 0) :
    x⁻¹^2 * value (p.over :: A) x - x^2 * value (p.under :: A) x =
      (x⁻¹-x) * value (p.along A) x := by
  rw [positive p A v,negative p A v]
  field_simp
  ring

def diff : List (Site ι) → List (Gate ι) → ℝ → ℝ
  | [], A => value A
  | p :: L, A => fun x => diff L (p.over :: A) x - diff L (p.under :: A) x

theorem diff_perm (L : List (Site ι)) {A B : List (Gate ι)} (q : A.Perm B) (v : x ≠ 0) :
    diff L A x = diff L B x := by
  induction L generalizing A B with
  | nil => exact permute q v
  | cons p L ih =>
    simp only [diff,ih (q.cons p.over),ih (q.cons p.under)]

theorem diff_front (L : List (Site ι)) (p : Site ι) (A : List (Gate ι)) (v : x ≠ 0) :
    diff (p :: L) A x =
      (x-x⁻¹) * (diff L (p.along A) x - delta x * diff L (p.across A) x) := by
  induction L generalizing A with
  | nil =>
    simp only [diff,positive p A v,negative p A v,delta]
    ring
  | cons q L ih =>
    have t : diff (p :: q :: L) A x = diff (p :: L) (q.over :: A) x -
        diff (p :: L) (q.under :: A) x := by
      rw [diff,diff,diff,diff,diff]
      simp only [diff_perm L (List.Perm.swap _ p.over A) v,diff_perm L (List.Perm.swap _ p.under A) v]
      ring
    rw [t,ih,ih]
    simp only [diff]
    have r (i j k : Gate ι) : diff L (k::i::j::A) x = diff L (i::j::k::A) x :=
      diff_perm L ((List.Perm.swap i k _).trans ((List.Perm.swap j k _).cons i)) v
    unfold Site.along Site.across
    rw [r _ _ q.over,r _ _ q.under,r _ _ q.over,r _ _ q.under]
    ring

theorem finite_type (L : List (Site ι)) (A : List (Gate ι)) : Order L.length (diff L A) := by
  induction L generalizing A with
  | nil => exact .start (laurent A)
  | cons p L ih =>
    apply (((ih (p.along A)).sub ((ih (p.across A)).factor Laurent.delta)).mul Order.step).congr
    intro x h
    rw [diff_front _ _ _ h,mul_comm, mul_comm (delta x)]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
