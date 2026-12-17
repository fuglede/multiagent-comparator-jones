import ArborescentTopology.AlexanderNormalization

/-!
# The normalized jet for all windings under markings and horizontal sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

attribute [local instance] Branched.two_pos

variable {A B : Set Ball} {U : Piece A} {W : Piece B} {x y : V}
variable {u v : ℚ}

structure Measures (U : Piece A) (x : V) (u : ℚ) : Prop where
  profile : Profile U.cover.port x
  extension : LocalExtension U.X
  finite : FinitePiece U x
  jet : ∀ n : ℤ, n ≠ 0 → ∀ (c : Cochain U.X ℤ) (h : Closed c),
    Traces U.cover.port x c (-n) → ∀ [Module.Finite ℚ (H1 (Sheet c))],
      Normalized (characteristic h) ((n:ℚ)^2 * u)

theorem horizontal : Measures Piece.horizontal ⟨1,0⟩ 0 where
  profile := horizontal_profile
  extension := solid_extension
  finite := horizontal_finite
  jet n t c h u _ := by
    have j : Subsingleton (H1 (Sheet c)) := one_trivial fun _ =>
      solid_leaf Piece.horizontal.cover.embedding.continuous horizontal_profile.primitive
        u (neg_ne_zero.mpr t) h
    rw [trivial_polynomial h j,mul_zero]
    exact Normalized.one

theorem Measures.marked (s : Measures U x u) (g : M) (l : V) (w : g.det = 1) :
    Measures (U.mark g l w) (g.act x) u :=
  ⟨s.profile.marked g l w,s.extension,s.finite.marked s.profile g l w,
    fun n k c h t z => @Measures.jet _ _ _ _ s n k c h (undo_mark s.profile g l w h t) z⟩

theorem Measures.move (s : Measures U x u) (e : Ball.Relative A B) :
    Measures (U.move e) x u := ⟨s.profile,s.extension,s.finite,s.jet⟩

def combine (x y : V) (u v : ℚ) :=
  (y.q:ℚ)^2*u + (x.q:ℚ)^2*v + ((x.q:ℚ)^2-1)*((y.q:ℚ)^2-1)

theorem Measures.sum (s : Measures U x u) (t : Measures W y v)
    (a : Primitive (x.sum y)) : Measures (U.sum W) (x.sum y) (combine x y u v) := by
  have p := s.profile
  have q := t.profile
  refine ⟨p.sum q a,extend_sum s.extension t.extension,
    s.finite.sum t.finite p q s.extension t.extension a,?_⟩
  let P := attachments U.cover W.cover
  change ∀ n : ℤ, n ≠ 0 → ∀ (c : Cochain P.Space ℤ) (h : Closed c),
    Traces (outer U.cover W.cover) (x.sum y) c (-n) → ∀ [Module.Finite ℚ (H1 (Sheet c))],
      Normalized (characteristic h) ((n:ℚ)^2 * combine x y u v)
  intro n k c h w _
  obtain ⟨b,d,_⟩ := weights p q a h w
  have L (e : y.q ≠ 0) := s.finite _ (mul_ne_zero k e) _ (h.pullback P.left_continuous) b
  have R (e : x.q ≠ 0) := t.finite _ (mul_ne_zero k e) _ (h.pullback P.right_continuous) d
  by_cases i : x.q = 0
  · have j := right_unit a i
    have m : y.q ≠ 0 := by rcases j with e|e <;> omega
    have := L m
    rw [static_left P h (left_zero p q a h w i)]
    convert s.jet _ (mul_ne_zero k m) _ (h.pullback P.left_continuous) b using 1
    rcases j with e|e <;> simp [combine,i,e]
  by_cases j : y.q = 0
  · have := R i
    rw [static_right P h (right_zero p q a h w j)]
    convert t.jet _ (mul_ne_zero k i) _ (h.pullback P.right_continuous) d using 1
    rcases left_unit a j with e|e <;> simp [combine,j,e]
  have := L j
  have := R i
  have S := s.jet _ (mul_ne_zero k j) _ (h.pullback P.left_continuous) b
  have T := t.jet _ (mul_ne_zero k i) _ (h.pullback P.right_continuous) d
  have G := sum_polynomial p q s.extension t.extension a h w k i j
  convert normalized_sum k i j a.parts.2.2 S T G using 1
  unfold combine
  push_cast
  ring

end Jones.Arborescent.Pillow.Geometry.Alexander
