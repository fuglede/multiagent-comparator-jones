import ArborescentTopology.StateDegrees

/-!
# Bounding the span read on an arbitrary spherical projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch CircuitOrder

namespace Bracket

variable {n : ℕ} {π : Equiv.Perm (Visit n)} {s t : Fin n → Bool}

open Raw.Laurent
open Diagram (Series.knot Series.poly)

variable {K L : Set RoundThree} {r l w : ℤ}

theorem projected (D : Crossings K n) (e : Angle ≃ₜ K)
    (a : Next (D.index e) π) {c : Fin n → Bool}
    (b : polynomial π c r ≠ 0) (d : polynomial π c l ≠ 0) :
    r - l ≤ (n:ℤ) :=
  span (fun _ => a.all (D.index_injective e)) b d

/-- Only the two indicated coefficients are needed. Allow either
orientation convention on the sphere and an arbitrary monomial shift. -/
def Supports (K : Set RoundThree) (n : ℕ) (l r : ℤ) :=
  ∃ (D : Crossings K n) (e : Angle ≃ₜ K) (π : Equiv.Perm (Visit n))
    (c : Fin n → Bool) (k : ℤ) (b : Bool),
    Next (D.index e) π ∧ polynomial π c (k + if b then l else -l) ≠ 0 ∧
      polynomial π c (k + if b then r else -r) ≠ 0

theorem Supports.bound (a : Supports K n l r) : r - l ≤ (n:ℤ) := by
  obtain ⟨D,e,π,c,k,b,h,q,t⟩ := a
  have := projected D e h q t
  have := projected D e h t q
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega

/-- Coefficient transport to this particular projection, with either
sign convention for crossing handedness. -/
def Reads (K : Set RoundThree) (n : ℕ) (f : Poly) :=
  ∃ (D : Crossings K n) (e : Angle ≃ₜ K) (π : Equiv.Perm (Visit n))
    (c : Fin n → Bool) (b : Bool),
    Next (D.index e) π ∧ ∀ i, polynomial π c (if b then i else -i) = coeff f i

theorem Reads.ends {f : Poly} (a : Reads K n f) (x : coeff f l ≠ 0)
    (y : coeff f r ≠ 0) : Supports K n l r := by
  obtain ⟨D,e,π,c,b,h,u⟩ := a
  exact ⟨D,e,π,c,0,b,h,by rwa [zero_add,u],by rwa [zero_add,u]⟩

theorem Reads.span {f : Poly} (a : Reads K n f) (b : Raw.FamilyPoly.Span f w) :
    w ≤ (n:ℤ) := by
  obtain ⟨l,r,rfl,x,y,_⟩ := b
  exact (a.ends x y).bound

theorem family_span (k : 0 < n) {m : ℕ} (a : Reads K m (Diagram.Series.poly n n)) :
    7*n + 6 ≤ m := by
  have := a.span (Diagram.Series.span n k)
  omega

theorem projected_lower (P : Diagram.Presentation K) {f : Poly} (b : Raw.FamilyPoly.Span f w)
    (a : ∀ L, Ambient K L → Projection L (crossings K) → Reads L (crossings K) f) :
    w ≤ (crossings K:ℤ) := by
  obtain ⟨L,h,t⟩ := (minimum P).1
  exact (a L h t).span b

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
