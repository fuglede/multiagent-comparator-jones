import Proofs.FourStrandBurauDeterminant

/-!
# An integral norm constraint on the image of one arc

Use reciprocal parameters for the two slots of the invariant form.
The Gram identity works over any commutative ring, without inverting
the determinant of the form. Over the rationals Cayley–Hamilton
recovers the second pairing from the first and the reciprocal traces.
-/

namespace Jones.TL₄.ArcGram

open Lean.Grind

variable {K : Type} [CommRing K]

private def e : Column3 K := supported 0 1

/-- The unreduced scaling of the invariant form on the reduced module. -/
def form (t : K) (x y : Column3 K) : K :=
  x 0 * ((1+t)*y 0 - y 1) +
  x 1 * ((1+t)*y 1 - t*y 0 - y 2) +
  x 2 * ((1+t)*y 2 - t*y 1)

private theorem transpose (t ti : K) (inv : t*ti = 1) (x y : Column3 K) :
    form t x y = t * form ti y x := by
  unfold form
  grind

private theorem gen (t ti : K) (inv : t*ti = 1) (c : Crossing 3) (x y : Column3 K) :
    form t (burauGenerator ti t c x) (burauGenerator t ti c y) = form t x y := by
  obtain ⟨i,s⟩ := c
  rcases fin_three i with rfl | rfl | rfl <;> cases s <;>
    simp [burauGenerator,form] <;> grind

theorem invariant (t ti : K) (inv : t*ti = 1) (w : BraidWord 3) (x y : Column3 K) :
    form t (burauWord ti t w x) (burauWord t ti w y) = form t x y := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [burauWord,burauWord,gen t ti inv,ih]

private theorem norm_e (t : K) : form t e e = 1+t := by
  simp [form,e,supported] <;> grind

/-- Pair the first arc with its image. -/
def first (t ti : K) (w : BraidWord 3) : K :=
  form t e (burauWord t ti w e)

/-- Pair the first arc with its image under the square. -/
def second (t ti : K) (w : BraidWord 3) : K :=
  form t e (burauWord t ti w (burauWord t ti w e))

/-- Determinant of the three columns e, B e, B² e. -/
def cyclicDet (t ti : K) (w : BraidWord 3) : K :=
  let x := burauWord t ti w e
  let y := burauWord t ti w x
  x 1*y 2 - x 2*y 1

private def det (a b c d f g h i j : K) : K :=
  a*(f*j-g*i) - b*(d*j-g*h) + c*(d*i-f*h)

set_option maxHeartbeats 800000 in
private theorem gram (t : K) (x y u v : Column3 K) :
    det (form t e e) (form t e x) (form t e y)
        (form t u e) (form t u x) (form t u y)
        (form t v e) (form t v x) (form t v y) =
      (1+t)*(1+t*t)*(x 1*y 2-x 2*y 1)*(u 1*v 2-u 2*v 1) := by
  simp [det,form,e,supported]
  grind

/-- The numerator of the Laurent norm in the t variable. The final
two arguments are the reciprocal evaluations of the two pairings. -/
def numerator (t h j hi ji : K) : K :=
  let l := 1+t
  l^3 - 2*t*l*h*hi - t*l*j*ji + t*h^2*ji + t^2*hi^2*j

theorem gram_norm (t ti : K) (inv : t*ti = 1) (w : BraidWord 3) :
    numerator t (first t ti w) (second t ti w) (first ti t w) (second ti t w) =
      (1+t)*(1+t*t)*cyclicDet t ti w*cyclicDet ti t w := by
  let b := burauWord t ti w
  let bi := burauWord ti t w
  have eq := gram t (b e) (b (b e)) (bi e) (bi (bi e))
  have iso (x y : Column3 K) : form t (bi x) (b y) = form t x y :=
    invariant t ti inv w x y
  rw [iso,iso,iso,iso,iso,transpose t ti inv (bi e) e,
      transpose t ti inv (bi (bi e)) e,norm_e] at eq
  unfold cyclicDet
  rw [← eq]
  change numerator t (first t ti w) (second t ti w) (first ti t w) (second ti t w) =
    det (1+t) (first t ti w) (second t ti w)
      (t*first ti t w) (1+t) (first t ti w)
      (t*second ti t w) (t*first ti t w) (1+t)
  unfold numerator det
  grind

private theorem pair_zero (t a b c : K) (x u v s z : Column3 K)
    (eq : ∀ i, u i - a*v i + b*s i - c*z i = 0) :
    form t x u - a*form t x v + b*form t x s - c*form t x z = 0 := by
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  unfold form
  grind

/-- Evaluate the second pairing without evaluating a squared braid. -/
def fromTrace (t d tr tri h hi : K) : K :=
  tr*h - d*(1+t)*tri + d*t*hi

theorem second_eq (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1) (w : BraidWord 3) :
    second t t⁻¹ w = fromTrace t ((-t)^writhe w)
      (standardBurauTrace t t⁻¹ w) (standardBurauTrace t⁻¹ t w)
      (first t t⁻¹ w) (first t⁻¹ t w) := by
  have inv := Rat.mul_inv_cancel t ht
  let b := burauWord t t⁻¹ w
  let bi := burauWord t⁻¹ t w
  have eq := pair_zero t (standardBurauTrace t t⁻¹ w)
    ((-t)^writhe w * standardBurauTrace t⁻¹ t w) ((-t)^writhe w)
    (bi e) (b (b (b e))) (b (b e)) (b e) e
    (standardBurau_cayleyHamilton t ht hne w e)
  have iso (x y : Column3 Rat) : form t (bi x) (b y) = form t x y :=
    invariant t t⁻¹ inv w x y
  rw [iso,iso,iso,norm_e,transpose t t⁻¹ inv (bi e) e] at eq
  unfold second fromTrace first
  unfold b bi at eq
  grind

end Jones.TL₄.ArcGram
