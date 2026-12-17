import ArborescentTopology.SplitExact
import ArborescentTopology.PolynomialImports

/-!
# The characteristic polynomial in a short exact sequence
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {A B C : Type}
    [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A]
    [AddCommGroup B] [Module ℚ B] [Module.Finite ℚ B]
    [AddCommGroup C] [Module ℚ C] [Module.Finite ℚ C]


open Module.Free Matrix

theorem intertwines (f : Module.End ℚ A) (g : Module.End ℚ B) (e : A ≃ₗ[ℚ] B)
    (u : ∀ a, e (f a) = g (e a)) : f.charpoly = g.charpoly := by
  have t : e.conj f = g := by
    apply LinearMap.ext
    intro b
    rw [LinearEquiv.conj_apply_apply,u,e.apply_symm_apply]
  rw [← t,LinearEquiv.charpoly_conj]

theorem triangular (f : Module.End ℚ A) (g : Module.End ℚ B) (T : Module.End ℚ (A × B))
    (l : ∀ a, T (a,0) = (f a,0)) (r : ∀ z, (T z).2 = g z.2) :
    T.charpoly = f.charpoly * g.charpoly := by
  classical
  let a := chooseBasis ℚ A
  let b := chooseBasis ℚ B
  let m := LinearMap.toMatrix (a.prod b) (a.prod b) T
  have t : m = fromBlocks (LinearMap.toMatrix a a f)
      (m.submatrix Sum.inl Sum.inr) 0 (LinearMap.toMatrix b b g) := by
    ext i j : 1
    cases i <;> cases j
    · simp [m,LinearMap.toMatrix_apply,Module.Basis.prod_apply,l]
    · rfl
    · simp [m,LinearMap.toMatrix_apply,Module.Basis.prod_apply,l]
    simp [m,LinearMap.toMatrix_apply,Module.Basis.prod_apply,r]
  rw [← LinearMap.charpoly_toMatrix T (a.prod b)]
  change m.charpoly = _
  rw [t,charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

theorem short_polynomial (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (l : Function.Injective f) (t : LinearMap.range f = LinearMap.ker g)
    (r : Function.Surjective g)
    (U : Module.End ℚ A) (V : Module.End ℚ B) (W : Module.End ℚ C)
    (u : ∀ x, f (U x) = V (f x)) (v : ∀ y, g (V y) = W (g y)) :
    V.charpoly = U.charpoly * W.charpoly := by
  obtain ⟨e,j,k⟩ := split_exact f g l t r
  rw [← LinearEquiv.charpoly_conj e.symm V]
  apply triangular
  · intro a
    apply e.injective
    simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,e.apply_symm_apply,j,u]
  intro z
  rw [LinearEquiv.conj_apply_apply,← k,e.apply_symm_apply,v,LinearEquiv.symm_symm,k]

end Jones.Arborescent.Pillow.Geometry.Alexander
