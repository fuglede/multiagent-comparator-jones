import ArborescentTopology.DualMap

/-!
# A cycle away from a proposed feedback set gives a nonnegative circulation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

open PlanarData
variable {S : Set (Visit n)}

theorem periodic {X : Type} [Finite X] [Nonempty X] (g : X → X) :
    ∃ (x : X) (m : ℕ), 0 < m ∧ g^[m] x = x := by
  obtain ⟨y⟩ := ‹Nonempty X›
  obtain ⟨l,r,j,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun m => g^[m] y)
  have f (a b : ℕ) (u : a < b) (v : g^[a] y = g^[b] y) :
      ∃ (x : X) (m : ℕ), 0 < m ∧ g^[m] x = x := by
    refine ⟨g^[a] y,b-a,by omega,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel u.le]
    exact v.symm
  exact (lt_or_gt_of_ne j).elim (fun k => f l r k h) (fun k => f r l k h.symm)

theorem no_source (p : ¬ Feedback π S) :
    ∃ (f : ℕ → Visit n) (m : ℕ), 0 < m ∧ f m = f 0 ∧
      (∀ j, f j ∉ S) ∧ ∀ j, (f j).1 = (π (f (j+1))).1 := by
  unfold Feedback at p
  push Not at p
  obtain ⟨M,k,t⟩ := p
  have := k.to_subtype
  choose b a u using fun i : M => t i.val i.prop
  let e (i : M) := π.symm (i.val,b i)
  let g (i : M) : M := ⟨(e i).1,u i⟩
  obtain ⟨x,m,h,j⟩ := periodic g
  refine ⟨fun i => e (g^[i] x),m,h,congrArg e j,fun i => a _,?_⟩
  intro i
  dsimp only
  rw [Function.iterate_succ_apply']
  change _ = (π (π.symm _)).1
  rw [Equiv.apply_symm_apply]

theorem incoming_point (v : Visit n) (i : Fin n) :
    point v (π.symm (i,false)) + point v (π.symm (i,true)) = point (π v).1 i := by
  rw [← outgoing_single]
  simp only [PlanarData.point,Pi.single_apply,Equiv.symm_apply_eq]

theorem circulation (p : ¬ Feedback π S) :
    ∃ x : Visit n → ℚ, Balanced π x ∧ (∀ v, 0 ≤ x v) ∧ (∃ v, 0 < x v) ∧ ∀ v ∈ S, x v = 0 := by
  obtain ⟨f,m,z,h,a,u⟩ := no_source p
  let x (v) := ∑ i ∈ Finset.range m, point (f i) v
  have r (v : Visit n) (i : ℕ) : 0 ≤ point (f i) v := by simp [PlanarData.point,Pi.single_apply];split <;> simp
  refine ⟨x,?_,fun v => Finset.sum_nonneg fun i _ => r v i,⟨f 0,?_⟩,?_⟩
  · intro j
    apply sub_eq_zero.mp
    unfold x
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    let t (i) := point (π (f i)).1 j
    have d : t m = t 0 := by unfold t;rw [h]
    convert (Finset.sum_range_sub t m).trans (sub_eq_zero.mpr d) using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [outgoing_single,incoming_point,u]
  · exact Finset.sum_pos' (fun i _ => r _ i) ⟨0,Finset.mem_range.mpr z,by simp [PlanarData.point]⟩
  intro v t
  exact Finset.sum_eq_zero fun i _ => by
    have k : v ≠ f i := fun e => a i (e ▸ t)
    simp [PlanarData.point,k]

end Jones.Arborescent.Pillow.Geometry.Screen
