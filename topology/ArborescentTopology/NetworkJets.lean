import ArborescentTopology.LaurentDivision

/-!
# From agreement at each finite order to the spherical Jones polynomial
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

variable {A B C D : Network}

def Agree (n : ℕ) (f g : ℝ → ℝ) := Order n (fun x => f x - g x)

theorem Agree.refl (n : ℕ) (f : ℝ → ℝ) : Agree n f f :=
  (Order.zero n).congr (by simp)

theorem Agree.of_eq (n : ℕ) (p : ∀ x : ℝ, x ≠ 0 → f x = g x) :
    Agree n f g := (Order.zero n).congr fun x t => sub_eq_zero.mpr (p x t)

theorem Agree.symm (h : Agree n f g) : Agree n g f :=
  ((Order.zero _).sub h).congr (by intro _ _;ring)

theorem Agree.trans {u : ℝ → ℝ} (p : Agree n f g) (q : Agree n g u) : Agree n f u :=
  (Order.add p q).congr (by intro _ _;ring)

theorem Agree.mul {u v : ℝ → ℝ} (p : Agree n f g) (q : Agree n u v) (t : Laurent g) (l : Laurent u) :
    Agree n (fun x => f x*u x) (fun x => g x*v x) :=
  ((Order.factor p l).add (Order.factor q t)).congr (by intro _ _;ring)

theorem Agree.separate (p : ∀ n : ℕ, Agree n f g) (t : x ≠ 0) : f x = g x :=
  sub_eq_zero.mp (Order.separate (f := fun x => f x - g x) p t)

theorem Agree.closed (p : ∀ k : ℕ, Agree k (ofVisits π c).value (ofVisits τ d).value) :
    Equal π c τ d := by
  intro x α _ h
  rw [← total_visits,← total_visits,Network.test _ h,Network.test _ h]
  exact Agree.separate p h.ne

theorem Agree.projection {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : Diagram.IsCircle K} {b : Diagram.IsCircle L}
    (p : ∀ k : ℕ, Agree k (P.diagram a).value (Q.diagram b).value) :
    P.polynomial a = Q.polynomial b := by
  obtain ⟨D⟩ := P.list
  obtain ⟨E⟩ := Q.list
  obtain ⟨u⟩ := a
  obtain ⟨v⟩ := b
  obtain ⟨π,r⟩ := Bracket.ordered D u
  obtain ⟨τ,s⟩ := Bracket.ordered E v
  refine Equal.projection P Q r s (Agree.closed fun k => ?_)
  exact ((Agree.of_eq k (fun _ t => (P.read ⟨u⟩ r).value t)).symm.trans (p k)).trans
    (Agree.of_eq k (fun _ t => (Q.read ⟨v⟩ s).value t))

theorem Order.strip (p : Laurent f) (h : Order (n+1) (fun x => (x-1)*f x)) : Order n f := by
  obtain ⟨a,t,w⟩ := h
  refine ⟨a,t,fun x k => p.off (((Laurent.id.sub Laurent.one).pow n).mul t) ?_ k⟩
  intro y j l
  have v := w y j
  dsimp only at v
  rw [pow_succ',mul_assoc] at v
  exact mul_left_cancel₀ (sub_ne_zero.mpr l) v

theorem Order.strip_step (p : Laurent f) (h : Order (n+1) (fun x => (x⁻¹-x)*f x)) :
    Order n f := by
  have q := (Laurent.one.add Laurent.inv).neg
  apply Order.cancel p q (by norm_num)
  apply Order.strip (p.mul q)
  exact h.congr (by intro x t;field_simp;ring)

theorem Network.circle :
    ∀ x, x ≠ 0 → (network Unit []).value x = delta x := by
  intro x t
  refine (Network.laurent _).test Laurent.delta ?_ t
  intro y α _ h
  rw [← Network.test _ h,total_network,h.size]
  simp [weightList]

theorem Move.agree (p : Move A B) (k) : Agree k A.value B.value :=
  .of_eq k fun _ t => p.value t

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
