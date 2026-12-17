import ArborescentTopology.AlternatingEdges

/-!
# The two-color evaluation of an arbitrary cyclic diagram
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

variable {f : Visit n → Bool}

theorem alt_iff (f : Visit n → Bool) : Alternating π f ↔ ∀ v, f (π.symm v) = !(f v) := by
  unfold Alternating changeAt
  apply forall_congr'
  intro v
  cases f v <;> cases f (π.symm v) <;> decide

theorem Alternating.half (p : Alternating π f) :
    (Finset.univ.filter (fun v => f v = true)).card = n := by
  let e : {v // f v = true} ≃ {v // ¬f v = true} :=
    { toFun := fun v => ⟨π.symm v.val,by rw [(alt_iff f).mp p,v.prop];decide⟩
      invFun := fun v => ⟨π v.val,by
        have h := (alt_iff f).mp p (π v.val)
        rw [π.symm_apply_apply] at h
        have q := v.prop
        cases t : f (π v.val) <;> simp [h,t] at q ⊢⟩
      left_inv := fun _ => Subtype.ext (π.apply_symm_apply _)
      right_inv := fun _ => Subtype.ext (π.symm_apply_apply _) }
  have t := Fintype.card_congr e
  rw [Fintype.card_subtype_compl,Fintype.card_subtype,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at t
  omega

theorem Alternating.product (p : Alternating π f) : ∏ v, spin (f v) = (-1:ℝ)^n := by
  unfold spin
  rw [Finset.prod_ite,Finset.prod_const,p.half]
  simp

theorem box_one (s a b u v : Bool) :
    box 1 s a b u v = if a = !u ∧ b = !v then -(spin u * spin v) else 0 := by
  rw [box_eq]
  have t : parameter 1 s = 1 := by cases s <;> simp [parameter]
  rw [t]
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num [cross,same,spin]

theorem contribution (π : Equiv.Perm (Visit n)) (c) (f : Visit n → Bool) :
    ∏ i, vertex π c 1 f i = if Alternating π f then 1 else 0 := by
  by_cases a : Alternating π f
  · rw [ite_eq_left a]
    have q (i) : vertex π c 1 f i = (-1:ℝ) * (∏ b, spin (f (i,b))) := by
      rw [vertex,box_one,(alt_iff f).mp a,(alt_iff f).mp a,ite_eq_left (by simp),Fintype.prod_bool]
      ring
    simp only [q,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← Fintype.prod_prod_type (fun v : Visit n => spin (f v)),a.product,← mul_pow]
    simp
  rw [ite_eq_right a]
  rw [alt_iff] at a
  push Not at a
  obtain ⟨⟨i,b⟩,h⟩ := a
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [vertex,box_one,ite_eq_right]
  cases b
  · exact fun t => h t.1
  exact fun t => h t.2

theorem palette_one : Palette 1 Bool := ⟨one_pos,by norm_num [delta]⟩

theorem cyclic_one (p : Cyclic π) (c) : (ofVisits π c).value 1 = 2 := by
  rw [← Network.test _ palette_one,total_visits,closed]
  split
  · norm_num
  rename_i h
  let o : Visit n := (⟨0,Nat.pos_of_ne_zero h⟩,false)
  have q := alternating_count p o
  rw [Fintype.card_subtype] at q
  simp only [partitionSum,contribution,← Finset.sum_filter,Finset.sum_const,q]
  norm_num

open Diagram

theorem projection_one {K : Set RoundThree} (P : Projection K n) (a : IsCircle K) :
    (P.diagram a).value 1 = 2 := by
  obtain ⟨D⟩ := P.list
  obtain ⟨u⟩ := a
  obtain ⟨π,p⟩ := Bracket.ordered D u
  rw [(P.read ⟨u⟩ p).value one_ne_zero]
  exact cyclic_one (fun _ => p.all (D.index_injective u)) _

theorem compare_all {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ j : ℕ, Compares (j+1) (P.diagram a) (Q.diagram b)) :
    P.polynomial a = Q.polynomial b :=
  compare_projection p (by rw [projection_one,projection_one];norm_num)

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
