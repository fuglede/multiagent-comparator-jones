import ArborescentTopology.Forcing

/-!
# A full circuit of the knot with ordered overcrossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch
attribute [local irreducible] Ball.pt hem atHeight

variable {K : Set RoundThree} {n m : ℕ}

namespace Crossings

variable (D : Crossings K n)

/-- The parameter interval makes one circuit, starting and ending at
the first overcrossing. The order is stored as a permutation. -/
structure Circuit (D : Crossings K n) where
  run : ℝ → K
  cont : Continuous run
  ix : Fin n ≃ Fin n
  p : ℕ → ℝ
  inc : ∀ {i j : ℕ}, i < j → j ≤ n → p i < p j
  at_hi : ∀ i, run (p i.val) = D.hi (ix i)
  close : run (p n) = run (p 0)
  inj : Set.InjOn run (Set.Ico (p 0) (p n))

theorem sorted {f : Fin n → ℝ} (a : Function.Injective f) :
    ∃ perm : Fin n ≃ Fin n, StrictMono (f ∘ perm) := by
  let s := Finset.univ.image f
  have t : s.card = n := by rw [Finset.card_image_of_injective _ a,Finset.card_univ,Fintype.card_fin]
  let e := s.orderIsoOfFin t
  have k (i) : ∃ j, f j = (e i).val := by
    obtain ⟨j,_,b⟩ := Finset.mem_image.mp (e i).prop
    exact ⟨j,b⟩
  choose v b using k
  have l : StrictMono (f ∘ v) := by
    intro i j h
    simp only [Function.comp_apply,b]
    exact e.strictMono h
  have r : Function.Injective v := fun i j h => l.injective (congrArg f h)
  exact ⟨Equiv.ofBijective v ⟨r,Finite.injective_iff_surjective.mp r⟩,l⟩

theorem circuit (k : IsCircle K) (z : 0 < n) : Nonempty D.Circuit := by
  obtain ⟨e⟩ := k
  let γ := e ∘ phase
  let f (i) := ((AddCircle.equivIco (2:ℝ) 0) (e.symm (D.hi i))).val
  have t (i) : γ (f i) = D.hi i :=
    (congrArg e AddCircle.coe_equivIco).trans (e.apply_symm_apply _)
  have m (i) : f i ∈ Set.Ico (0:ℝ) (0+2) :=
    ((AddCircle.equivIco (2:ℝ) 0) (e.symm (D.hi i))).prop
  obtain ⟨perm,l⟩ := sorted (f := f) fun i j h =>
    D.distinct ((t i).symm.trans ((congrArg γ h).trans (t j)))
  let b := f (perm ⟨0,z⟩)
  let p (i : ℕ) := if h : i < n then f (perm ⟨i,h⟩) else b+2
  have v (i : Fin n) : p i.val = f (perm i) := dite_eq_left i.prop
  have r : p 0 = b := dite_eq_left z
  have q : p n = b+2 := dite_eq_right (lt_irrefl _)
  refine ⟨γ,e.continuous.comp phase_quotient.continuous,perm,p,?_,?_,?_,?_⟩
  · intro i j a u
    have d := a.trans_le u
    rw [v ⟨i,d⟩]
    rcases u.eq_or_lt with rfl|w
    · rw [q]
      exact (m _).2.trans_le (add_le_add_left (m (perm ⟨0,z⟩)).1 _)
    rw [v ⟨j,w⟩]
    exact l (show (⟨i,d⟩ : Fin n) < ⟨j,w⟩ from a)
  · intro i
    rw [v,t]
  · rw [q,r]
    exact congrArg e (AddCircle.coe_add_period 2 b)
  rw [q,r]
  exact fun _ a _ d h => (AddCircle.coe_eq_coe_iff_of_mem_Ico a d).mp (e.injective h)

end Crossings

end Jones.Arborescent.Pillow.Geometry.Screen
