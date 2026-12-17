import ArborescentTopology.OrientedFirst

/-!
# Exact ambient unknot criterion for the oriented state sum, with no external invariance input
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram.AtOne

open Raw Raw.Moves Raw.Laurent Resolution Flow

open Three

theorem single_shift {p : Poly} {a n : ℤ} (m : Monomial p) (e : V.UnitVal a) :
    Monomial (times a n p) := by
  obtain ⟨b,k,u,h⟩ := m
  refine ⟨a*b,n+k,signs_mul e u,fun j => ?_⟩
  rw [coeff,weight_times,Laurent.single p b k h]
  simp [eq_comm]

theorem monomial_one (p : Poly) (h : Monomial p) (a : total p = 1) (b : slope p = 0) :
    ∀ j, coeff p j = if j = 0 then 1 else 0 := by
  obtain ⟨u,n,_,e⟩ := h
  rw [total,Laurent.single p u n e,mul_one] at a
  subst u
  rw [slope,Laurent.single p _ _ e,one_mul,id] at b
  subst n
  exact e

theorem substitute_back (p : Poly) (n : ℤ) :
    coeff (substitute p) (-4*n) = coeff p n := by
  unfold coeff
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,k⟩ := v
    simp only [substitute,weight,ih,show -4*k = -4*n ↔ k = n by omega]

theorem oriented_one (d e : Diagram) (h : SingleCycle d e)
    (u : Monomial (closed d.raw e.raw)) :
    ∀ n, coeff (polynomial d e) n = if n = 0 then 1 else 0 := by
  have v : Monomial (jones d.raw e.raw (writhe d e)) :=
    single_shift u (by unfold V.UnitVal;split <;> simp)
  obtain ⟨a,b⟩ := normalized_first d e h
  intro n
  rw [← substitute_back,oriented_expansion _ _ h,monomial_one _ v a b]
  simp

theorem total_readT (p : Poly) : total (readT p) = total p := by
  unfold total
  induction p with
  | nil => rfl
  | cons v p ih => obtain ⟨a,k⟩ := v;rw [readT,weight,weight,ih]

theorem single_of_one (d e : Diagram)
    (h : ∀ n, coeff (polynomial d e) n = if n = 0 then 1 else 0) : SingleCycle d e := by
  have t : total (polynomial d e) = 1 := (Laurent.single _ 1 0 h _).trans (one_mul _)
  apply (odd_iff d e).mp
  rw [polynomial,total_readT,jones,total_times] at t
  split at t <;> simp only [one_mul,neg_one_mul] at t <;> omega

variable {K L : Set RoundThree} (P : Presentation K)

/-- Coefficientwise equality, with no choice of framing or monomial factor. -/
theorem jones_one_iff :
    (∀ n, coeff P.coefficients n = if n = 0 then 1 else 0) ↔ Unknotted K := by
  constructor
  · intro h
    have m := single_of_one P.left P.right h
    exact P.realizes.trans (detects _ _ m h)
  intro k
  have u := (Direct.simple_unit P ((Direct.simple_iff P).mpr k)).1
  exact oriented_one _ _ (P.single u.connected) ((Direct.monomial_iff P).mpr k)

theorem one_invariant (Q : Presentation L) (a : Ambient K L) :
    (∀ n, coeff P.coefficients n = if n = 0 then 1 else 0) ↔
    (∀ n, coeff Q.coefficients n = if n = 0 then 1 else 0) := by
  rw [jones_one_iff,jones_one_iff]
  exact ⟨fun h => a.symm.trans h,fun h => a.trans h⟩

theorem one_sphere_iff {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {r : X → RoundThree} {τ : X → X} (h : Branched.BranchMap r τ K) (k : Charts.Standard τ) :
    (∀ n, coeff P.coefficients n = if n = 0 then 1 else 0) ↔ Nonempty (X ≃ₜ RoundThree) :=
  (jones_one_iff P).trans (Graph.cover_sphere_iff P h k).symm

end Jones.Arborescent.Pillow.Geometry.Diagram.AtOne
