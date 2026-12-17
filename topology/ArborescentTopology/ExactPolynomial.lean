import ArborescentTopology.BlockPolynomial

/-!
# The alternating product of characteristic polynomials in a five-term sequence
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {A B C D E : Type}
    [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A]
    [AddCommGroup B] [Module ℚ B] [Module.Finite ℚ B]
    [AddCommGroup C] [Module ℚ C] [Module.Finite ℚ C]
    [AddCommGroup D] [Module ℚ D] [Module.Finite ℚ D]
    [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]


omit [Module.Finite ℚ A] [Module.Finite ℚ B] in
theorem onto_image (f : A →ₗ[ℚ] B) : Function.Surjective f.rangeRestrict :=
  LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f)

def restricted (f : A →ₗ[ℚ] B) (U : Module.End ℚ A) (V : Module.End ℚ B)
    (u : ∀ a, f (U a) = V (f a)) : Module.End ℚ (LinearMap.range f) :=
  V.restrict (by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_range.mpr ⟨U a,u a⟩)

omit [Module.Finite ℚ A] [Module.Finite ℚ B] in
theorem restrict_move (f : A →ₗ[ℚ] B) (U : Module.End ℚ A) (V : Module.End ℚ B)
    (u : ∀ a, f (U a) = V (f a)) (x : A) :
    f.rangeRestrict (U x) = restricted f U V u (f.rangeRestrict x) :=
  Subtype.ext (u x)

theorem exact_polynomial (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (j : C →ₗ[ℚ] D) (k : D →ₗ[ℚ] E)
    (l : Function.Injective f) (a : LinearMap.range f = LinearMap.ker g)
    (b : LinearMap.range g = LinearMap.ker j) (c : LinearMap.range j = LinearMap.ker k)
    (r : Function.Surjective k)
    (S : Module.End ℚ A) (T : Module.End ℚ B) (U : Module.End ℚ C)
    (V : Module.End ℚ D) (W : Module.End ℚ E)
    (s : ∀ x, f (S x) = T (f x)) (t : ∀ y, g (T y) = U (g y))
    (u : ∀ z, j (U z) = V (j z)) (v : ∀ w, k (V w) = W (k w)) :
    S.charpoly * U.charpoly * W.charpoly = T.charpoly * V.charpoly := by
  have B' := short_polynomial f g.rangeRestrict l (by rw [LinearMap.ker_rangeRestrict,a])
    (onto_image g) S T _ s (restrict_move _ _ _ t)
  have C' := short_polynomial (LinearMap.range g).subtype j.rangeRestrict
    Subtype.val_injective (by rw [Submodule.range_subtype,LinearMap.ker_rangeRestrict,b])
    (onto_image j) (restricted g T U t) U _ (fun _ => rfl) (restrict_move _ _ _ u)
  have D' := short_polynomial (LinearMap.range j).subtype k Subtype.val_injective
    (by rw [Submodule.range_subtype,c]) r (restricted j U V u) V W (fun _ => rfl) v
  rw [B',C',D']
  ring

end Jones.Arborescent.Pillow.Geometry.Alexander
