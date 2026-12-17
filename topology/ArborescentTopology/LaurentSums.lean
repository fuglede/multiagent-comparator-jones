import ArborescentTopology.ProjectionMoves

/-!
# Integral Laurent functions and tests with finitely many colors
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

def Laurent (f : ℝ → ℝ) := ∃ a, Expands f a

theorem Expands.equal (h : Expands f a) (l : Expands g a) (k : x ≠ 0) : f x = g x := by
  obtain ⟨S,u,e⟩ := h
  obtain ⟨T,v,r⟩ := l
  rw [e x k,r x k,extend u (Finset.subset_union_left (s₂ := T)),
    extend v (Finset.subset_union_right (s₁ := S))]

theorem Expands.cont (h : Expands f a) (k : x ≠ 0) : ContinuousAt f x := by
  obtain ⟨S,_,e⟩ := h
  have v : ContinuousAt (fun x : ℝ => ∑ j ∈ S, (a j:ℝ) * x^j) x := by
    fun_prop (disch := exact Or.inl k)
  exact v.congr (by filter_upwards [eventually_ne_nhds k] with y t using (e y t).symm)

theorem Laurent.cont (h : Laurent f) (k : x ≠ 0) : ContinuousAt f x := h.choose_spec.cont k

theorem Laurent.congr (h : Laurent f) (e : ∀ x : ℝ, x ≠ 0 → g x = f x) : Laurent g :=
  ⟨_,h.choose_spec.congr e⟩

theorem Laurent.add (h : Laurent f) (l : Laurent g) : Laurent (fun x => f x + g x) :=
  ⟨_,h.choose_spec.add l.choose_spec⟩

theorem Laurent.mono (k j : ℤ) : Laurent (fun x => (k:ℝ) * x^j) := ⟨_,Expands.mono k j⟩

theorem Laurent.one : Laurent (fun _ => 1) := (mono 1 0).congr (by simp)

theorem Laurent.id : Laurent (fun x => x) := (mono 1 1).congr (by simp)

theorem Laurent.inv : Laurent (fun x => x⁻¹) := (mono 1 (-1)).congr (by simp)

theorem Laurent.zero : Laurent (fun _ => 0) := (mono 0 0).congr (by simp)

theorem Laurent.sum {h : ι → ℝ → ℝ} (p : ∀ i, Laurent (h i)) (S : Finset ι) :
    Laurent (fun x => ∑ i ∈ S, h i x) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Laurent.zero
  | @insert i S d ih =>
    simp only [Finset.sum_insert d]
    exact (p i).add ih

theorem Laurent.mul (h : Laurent f) (l : Laurent g) : Laurent (fun x => f x * g x) := by
  obtain ⟨a,S,_,u⟩ := h
  obtain ⟨b,T,_,v⟩ := l
  apply (Laurent.sum (fun i => Laurent.sum (fun j => Laurent.mono (a i*b j) (i+j)) T) S).congr
  intro x t
  rw [u _ t,v _ t,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul,zpow_add₀ t]
  ring

theorem Laurent.neg (h : Laurent f) : Laurent (fun x => -f x) :=
  ((mono (-1) 0).mul h).congr (by simp)

theorem Laurent.sub (h : Laurent f) (l : Laurent g) : Laurent (fun x => f x - g x) :=
  (h.add l.neg).congr (by simp [sub_eq_add_neg])

theorem Laurent.pow (h : Laurent f) (m : ℕ) : Laurent (fun x => f x ^ m) := by
  induction m with
  | zero => simp only [pow_zero];exact Laurent.one
  | succ m ih => simp only [pow_succ];exact ih.mul h

theorem Laurent.delta : Laurent Model.delta := Laurent.id.add Laurent.inv

theorem Laurent.parameter (s : Bool) : Laurent (fun x => Model.parameter x s) := by
  cases s
  · exact Laurent.inv
  exact Laurent.id

theorem Laurent.test (h : Laurent f) (l : Laurent g)
    (u : ∀ (x : ℝ) (α : Type) [Fintype α], Palette x α → f x = g x) (t : x ≠ 0) : f x = g x := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,q⟩ := l
  have z : a = b := by
    choose y w using exists_palette
    have j : Function.Injective y := by
      intro k l e
      have m := (w k).size
      rw [e,(w l).size,Fintype.card_fin,Fintype.card_fin,Nat.cast_inj] at m
      omega
    apply p.unique q
    apply (Set.infinite_range_of_injective j).mono
    rintro _ ⟨k,rfl⟩
    exact ⟨(w k).ne,u _ _ (w k)⟩
  subst b
  exact p.equal q t

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
