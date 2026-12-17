import ArborescentTopology.ColorSymmetry

/-!
# Inserting a local knot cancels from the two-component quotient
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

variable [Fintype ι] {L : PatchList Bool n}

theorem Single.contraction (h : Single L) [Fintype α] (w : Palette x α)
    (A : List (Gate ι)) (a b : ι) :
    total x α (insert A (plugs a b L)) * delta x =
      total x α (network _ (.wire a b :: A)) * total x α (cap L) := by
  rw [total_insert,total_network,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [plugs_weight,h.scalar _ _ _ (g a),h.capped (g a),w.size]
  simp only [weightList,List.map_cons,List.prod_cons,Gate.cost]
  ring

theorem Single.product (h : Single L) (A : List (Gate ι)) (a b : ι) (v : x ≠ 0) :
    (insert A (plugs a b L)).value x * delta x =
      (network _ (.wire a b :: A)).value x * (cap L).value x := by
  refine ((Network.laurent _).mul Laurent.delta).test
    ((Network.laurent _).mul (Network.laurent _)) ?_ v
  intro x α _ w
  rw [← Network.test _ w,← Network.test _ w,← Network.test _ w]
  exact h.contraction w A a b

def TiesIn (L : PatchList Bool n) (M N : Network) :=
  ∃ (ι : Type) (_ : Fintype ι) (A : List (Gate ι)) (a b : ι),
    Move M (network ι (.wire a b :: A)) ∧ Move N (insert A (plugs a b L))

def Local (D E : PairData) :=
  ∃ (n : ℕ) (L : PatchList Bool n) (i : Bool), Single L ∧ TiesIn L D.both E.both ∧
    TiesIn L (D.part i) (E.part i) ∧ Move (D.part (!i)) (E.part (!i))

theorem TiesIn.product {M N} (t : TiesIn L M N) (h : Single L) (v : x ≠ 0) :
    N.value x * delta x = M.value x * (cap L).value x := by
  obtain ⟨_,_,A,a,b,p,q⟩ := t
  rw [p.value v,q.value v,h.product _ _ _ v]

variable {D E : PairData}

theorem PairData.split (D : PairData) (i) (x) :
    D.denom x = (D.part i).value x * (D.part (!i)).value x := by
  cases i
  · rfl
  exact mul_comm _ _

theorem Local.ratio (t : Local D E) : Near D.ratio E.ratio := by
  obtain ⟨_,L,i,l,q,p,r⟩ := t
  have v := ((D.laurent.mul E.laurent).mul Laurent.delta)
  refine ⟨_,(Order.start v).van,mul_ne_zero (mul_ne_zero D.unit E.unit) palette_one.nonzero,?_⟩
  intro x k m
  have w := right_ne_zero_of_mul m
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (left_ne_zero_of_mul m)
  rw [PairData.ratio,PairData.ratio,div_eq_div_iff b a]
  apply mul_right_cancel₀ w
  rw [D.split i,E.split i,r.value k]
  linear_combination ((D.part i).value x * (E.part (!i)).value x) * q.product l k -
    (D.both.value x * (E.part (!i)).value x) * p.product l k

theorem Near.difference {f g : ℝ → ℝ} (t : Near f g) (k) : Van k (fun x => f x - g x) := by
  obtain ⟨d,a,p,q⟩ := t
  exact (Van.zero k).off a p fun x v u => sub_eq_zero.mpr (q x v u).symm

theorem Local.agree (t : Local D E) (k) :
    Ratio k D.both.value E.both.value D.denom E.denom :=
  (D.separate E).mp (t.ratio.difference k)

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
